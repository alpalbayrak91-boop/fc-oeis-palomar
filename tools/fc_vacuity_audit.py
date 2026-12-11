#!/usr/bin/env python3
"""
ProofGate INV-08 / INV-09 statik Lean 4 formalizasyon denetcisi (v1.4).

SAAT-alpess758-202612101520 -> KOMUTAN-KURTAR-cd486c9cab -> KOMUTAN-KURTAR-a2791e0a51 v1.4 yukseltmesi:
- Yorum (-- ..., /- ... -/) ve dizgi literali ("...") maskelemesi
- Top-level `:=` ayirici: imza icindeki `let x := ...` veya `(α := ...)` baglamalarinda erken bolunmeyi onler
- INV-08A: korumasiz Set.ncard
- INV-08B: tur-duyarli korumasiz Nat cikarma (`.Composite` ve `Fact p.Prime` siralamalari taninir)
- INV-08C: korumasiz sInf / sSup
- INV-08D (v1.4): fonksiyon argumani (`riemannZeta s = 0`), alan erisimi (`0 < s.re`) ve kume insasi (`{s | ...}`)
  yanlis-pozitifleri giderilmis celiskili sifir/pozitif oncul veya acik False hipotezi denetimi
- INV-08E (v1.4): bosluksuz kesir (`1/n`, `(a)/(b)`), tam fonksiyon/us paydasi (`Real.exp x`, `(n : ℝ) ^ 2`) ve
  ozyinelemeli yapisal sifirdan-farklilik kapanisi (`a * b`, `a ^ k`, `Real.exp _`, `√c`, `Nat.centralBinom _`,
  `n : ℕ` icin `n + 1` / `4 * i + 1`, `primeFactors` ve `atTop` filtre korumalari)
- INV-09A: axiom / sorry / admit / native_decide
- INV-09B: yalniz `by decide` sonlu kontrol isaretleyici
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import List, Optional, Set, Tuple

SCHEMA_VERSION = "proofgate-inv08-09-v1.4"

DECL_START_RE = re.compile(
    r"(?m)^(?:\s*(?:@\[[^\]]*\]\s*)*)(?:private\s+|protected\s+|noncomputable\s+)*"
    r"(theorem|lemma|conjecture|def|abbrev|example)\s+([A-Za-z0-9_.'`«»]+)?"
)

SIGNED_TYPE_RE = re.compile(r"\b(?:Int|Rat|Real|Complex)\b|[ℤℚℝℂ]")
NAT_TYPE_RE = re.compile(r"\bNat\b|ℕ")
POS_LITERAL_RE = re.compile(r"^(?:[1-9]\d*(?:\.\d+)?|Real\.pi|π)\Z")
NONNEG_LITERAL_RE = re.compile(r"^(?:\d+|Real\.pi|π)\Z")


@dataclass(frozen=True)
class AuditRecord:
    schema_version: str
    file_path: str
    file_sha256: str
    decl_kind: str
    decl_name: str
    rule_id: str
    severity: str
    evidence: str


def strip_lean_comments(text: str, mask_strings: bool = True) -> str:
    """Satir (-- ...), yuvalanmis blok (/- ... -/) yorumlarini ve istege bagli dizgi iceriklerini konum koruyarak bosluklar."""
    out: List[str] = []
    i = 0
    n = len(text)
    block_depth = 0
    in_string = False

    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue

        if in_string:
            if ch == "\\" and i + 1 < n:
                out.append("  " if mask_strings else ch + nxt)
                i += 2
                continue
            if ch == '"':
                in_string = False
                out.append(ch)
                i += 1
                continue
            if mask_strings:
                out.append("\n" if ch == "\n" else " ")
            else:
                out.append(ch)
            i += 1
            continue

        if ch == '"':
            in_string = True
            out.append(ch)
            i += 1
        elif ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
        elif ch == "-" and nxt == "-":
            while i < n and text[i] != "\n":
                out.append(" ")
                i += 1
        else:
            out.append(ch)
            i += 1

    return "".join(out)


def _split_header_and_body(block: str) -> Tuple[str, str]:
    """Parantez disindaki ve `let ... :=` olmayan gercek bildirim govdesi `:=` noktasindan ayirir."""
    depth_paren = 0
    depth_brace = 0
    depth_bracket = 0
    in_let_head = False
    candidates: List[int] = []
    n = len(block)
    i = 0

    while i < n:
        ch = block[i]
        if ch == "(":
            depth_paren += 1
        elif ch == ")":
            depth_paren = max(0, depth_paren - 1)
        elif ch == "{":
            depth_brace += 1
        elif ch == "}":
            depth_brace = max(0, depth_brace - 1)
        elif ch == "[":
            depth_bracket += 1
        elif ch == "]":
            depth_bracket = max(0, depth_bracket - 1)
        elif depth_paren == 0 and depth_brace == 0 and depth_bracket == 0:
            if re.match(r"\blet\b", block[i:]) and (i == 0 or not (block[i - 1].isalnum() or block[i - 1] == "_")):
                in_let_head = True
            elif ch == ":" and i + 1 < n and block[i + 1] == "=":
                if in_let_head:
                    in_let_head = False
                else:
                    candidates.append(i)
                i += 2
                continue
            elif ch in (";", "\n") and in_let_head:
                # `let` satiri `:=` olmadan bittiyse sifirla
                pass
        i += 1

    if not candidates:
        if ":=" in block:
            h, b = block.split(":=", 1)
            return h.strip(), b.strip()
        return block.strip(), ""

    # Eger adaylardan biri `:= by` ise ve ilk aday degilse yine de ilk gercek top-level non-let `:=` gecerlidir
    split_at = candidates[0]
    return block[:split_at].strip(), block[split_at + 2 :].strip()


def split_declarations(clean_text: str) -> List[Tuple[str, str, str, str]]:
    """(kind, name, header, body) demetlerini cikarir."""
    matches = list(DECL_START_RE.finditer(clean_text))
    decls: List[Tuple[str, str, str, str]] = []
    for idx, m in enumerate(matches):
        start = m.start()
        end = matches[idx + 1].start() if idx + 1 < len(matches) else len(clean_text)
        block = clean_text[start:end].strip()
        kind = m.group(1)
        name = m.group(2) or f"<anonymous_{idx}>"
        header, body = _split_header_and_body(block)
        decls.append((kind, name, header, body))
    return decls


def _has_balanced_outer_parens(s: str) -> bool:
    if not (s.startswith("(") and s.endswith(")")):
        return False
    depth = 0
    for idx, ch in enumerate(s):
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
            if depth == 0 and idx < len(s) - 1:
                return False
    return depth == 0


def _normalize_expr(expr: str) -> str:
    """Parantez, fazladan bosluk ve tip donusumlerini (`(n : ℝ)` / `↑n` -> `n`) sadelestirir."""
    s = " ".join(expr.strip().split())
    while True:
        changed = False
        if _has_balanced_outer_parens(s):
            s = s[1:-1].strip()
            changed = True
        if s.startswith("↑"):
            s = s[1:].strip()
            changed = True
        cast_m = re.match(r"^(.+?)\s*:\s*(?:ℕ\+|PNat|ℕ|Nat|ℤ|Int|ℚ|Rat|ℝ|Real|ℂ|Complex|NNReal|ℝ≥0)\Z", s)
        if cast_m:
            s = cast_m.group(1).strip()
            changed = True
        if not changed:
            break
    return s


def _split_top_level_binop(s: str, op: str) -> Optional[List[str]]:
    """En ust parantez seviyesinde `op` operatorune gore parcalar (en az 2 parca varsa doner)."""
    parts: List[str] = []
    depth = 0
    last = 0
    n = len(s)
    op_len = len(op)
    i = 0
    while i < n:
        ch = s[i]
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif depth == 0 and s[i : i + op_len] == op:
            # `->` icindeki `-` veya `//` icindeki `/` vb. ayristir
            before = s[i - 1] if i > 0 else " "
            after = s[i + op_len] if i + op_len < n else " "
            if op in ("*", "+", "^"):
                parts.append(s[last:i].strip())
                last = i + op_len
                i += op_len
                continue
        i += 1
    if parts:
        parts.append(s[last:].strip())
        if all(parts):
            return parts
    return None


def _extract_binder_types(header: str) -> Tuple[Set[str], Set[str]]:
    """Imzadaki acik baglayicilardan Nat ve isaretli (Int/Rat/Real/Complex) degisken adlarini cikarir."""
    nat_vars: Set[str] = set()
    signed_vars: Set[str] = set()
    binder_re = re.compile(r"[({]\s*([A-Za-z_][A-Za-z0-9_'\s]*)\s*:\s*([^)}]+)[)}]")
    for m in binder_re.finditer(header):
        names_raw = m.group(1).strip()
        ty_raw = m.group(2).strip()
        names = [tok for tok in names_raw.split() if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*", tok)]
        if not names:
            continue
        if re.fullmatch(r"(?:ℕ\+|PNat|ℕ|Nat)", ty_raw):
            nat_vars.update(names)
        elif re.fullmatch(r"(?:ℤ|Int|ℚ|Rat|ℝ|Real|ℂ|Complex)", ty_raw):
            signed_vars.update(names)
    for m in re.finditer(
        r"(?:∀|forall|∃|exists|∑|∏|fun|λ)\s+([A-Za-z_][A-Za-z0-9_'\s]*)\s*:\s*(ℕ\+|PNat|ℕ|Nat|ℤ|Int|ℚ|Rat|ℝ|Real|ℂ|Complex)",
        header,
    ):
        names = [tok for tok in m.group(1).strip().split() if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*", tok)]
        if m.group(2) in ("ℕ+", "PNat", "ℕ", "Nat"):
            nat_vars.update(names)
        else:
            signed_vars.update(names)
    # Finset.Icc / Ico / Ioc / Ioo / range baglayicilari dogal sayi indeksidir
    for m in re.finditer(
        r"\b([A-Za-z_][A-Za-z0-9_']*)\s*∈\s*(?:Finset\.)?(?:range|Icc|Ico|Ioc|Ioo|primeFactors)\b",
        header,
    ):
        nat_vars.add(m.group(1))
    for m in re.finditer(r"\b([A-Za-z_][A-Za-z0-9_']*)\s*∈\s*[A-Za-z0-9_.']+\.primeFactors\b", header):
        nat_vars.add(m.group(1))
    return nat_vars, signed_vars


def _extract_nonzero_guards(header: str, nat_vars: Optional[Set[str]] = None) -> Set[str]:
    """Imzadaki hipotezlerden ve yerel baglayicilardan sifirdan-farklilik/pozitiflik ile korunan ifadeleri cikarir."""
    guards: Set[str] = set()
    patterns = [
        r"([A-Za-z0-9_.'()\s+\-*^]+?)\s*(?:≠|!=)\s*0\b",
        r"\b0\s*(?:≠|!=)\s*([A-Za-z0-9_.'()]+)",
        r"\b0\s*<\s*([A-Za-z0-9_.'()]+)",
        r"([A-Za-z0-9_.'()]+)\s*>\s*0\b",
        r"\b[1-9]\d*\s*(?:≤|<=|<)\s*([A-Za-z0-9_.'()]+)",
        r"([A-Za-z0-9_.'()]+)\s*(?:≥|>=|>)\s*[1-9]\d*\b",
        r"\b(?:NeZero|Pos|IsUnit)\s+([A-Za-z0-9_.'()]+)",
        r"\bNat\.Prime\s+([A-Za-z0-9_.'()]+)",
        r"([A-Za-z0-9_.'()]+)\.(?:Prime|Composite)\b",
    ]
    hyp_chunks: List[str] = []
    for m in re.finditer(r"[({\[]([^)}\]]+)[)}\]]", header):
        hyp_chunks.append(m.group(1))
    if "→" in header:
        hyp_chunks.extend(header.split("→")[:-1])
    if "->" in header:
        hyp_chunks.extend(header.split("->")[:-1])
    if "∧" in header:
        hyp_chunks.extend(header.split("∧"))

    for chunk in hyp_chunks:
        rhs = chunk.split(":", 1)[1] if ":" in chunk else chunk
        for pat in patterns:
            for m in re.finditer(pat, rhs):
                cand = _normalize_expr(m.group(1))
                if cand and not re.search(r"\b(?:theorem|lemma|def|abbrev|conjecture)\b", cand):
                    if " " in cand and not re.match(r"^[A-Za-z_][A-Za-z0-9_.']*(\s+[A-Za-z0-9_.'()+\-*^]+)+\Z", cand):
                        cand = _normalize_expr(cand.split()[-1])
                    guards.add(cand)

    # `Fact p.Prime` / `Fact (Nat.Prime p)`
    for m in re.finditer(r"\bFact\s*\(?\s*(?:Nat\.Prime\s+([A-Za-z0-9_.']+)|([A-Za-z0-9_.']+)\.Prime)\s*\)?", header):
        tok = m.group(1) or m.group(2)
        if tok:
            guards.add(_normalize_expr(tok))

    # `p ∈ n.primeFactors` veya `p ∈ Finset.Ioc 0 ...` / `Finset.Icc 1 ...` / `Finset.Ioo 0 ...`
    for m in re.finditer(r"\b([A-Za-z_][A-Za-z0-9_']*)\s*∈\s*[A-Za-z0-9_.'()]+\.primeFactors\b", header):
        guards.add(m.group(1))
    for m in re.finditer(
        r"\b([A-Za-z_][A-Za-z0-9_']*)\s*∈\s*(?:Finset\.)?(?:Icc\s+[1-9]\d*|Ioc\s+\d+|Ioo\s+\d+)\b",
        header,
    ):
        guards.add(m.group(1))

    # `Tendsto (fun n => ... / n) atTop` veya `∀ᶠ n in atTop` -> `atTop` filtresinde sonlu sifir noktasi ihmal edilir
    for m in re.finditer(r"(?:∀ᶠ|∃ᶠ)\s+([A-Za-z_][A-Za-z0-9_']*)\s*(?::\s*[^,\s]+)?\s+in\s+atTop\b", header):
        guards.add(m.group(1))
    for m in re.finditer(r"\bTendsto\s*\(\s*(?:fun|λ)\s+([A-Za-z_][A-Za-z0-9_']*)\b[^)]*\)\s*atTop\b", header):
        guards.add(m.group(1))

    # `n : ℕ+` / `n : PNat` baglayicilari (lambda/forall dahil) kesin pozitiftir (>= 1)
    for m in re.finditer(r"[({]\s*([A-Za-z_][A-Za-z0-9_'\s]*)\s*:\s*(?:ℕ\+|PNat)\s*[)}]", header):
        for tok in m.group(1).strip().split():
            if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*", tok):
                guards.add(tok)
    for m in re.finditer(
        r"(?:∀|forall|∃|exists|∑|∏|fun|λ)\s+([A-Za-z_][A-Za-z0-9_'\s]*)\s*:\s*(?:ℕ\+|PNat)(?![A-Za-z0-9_'])",
        header,
    ):
        for tok in m.group(1).strip().split():
            if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*", tok):
                guards.add(tok)

    # `r : Fin n` baglayicisi `Fin n` bos olmadigi icin `0 < n` (`n != 0`) zorlar
    for m in re.finditer(r"[({]\s*[^:)}]+\s*:\s*Fin\s+([A-Za-z_][A-Za-z0-9_']*)\s*[)}]", header):
        guards.add(m.group(1))

    # Nat degiskenleri uzerinde gecisken pozitiflik kapanisi (orn. `1 < q` ve `q < p` => `p` sifirdan farkli)
    if nat_vars:
        order_pairs = []
        for chunk in hyp_chunks:
            rhs = chunk.split(":", 1)[1] if ":" in chunk else chunk
            for m in re.finditer(r"\b([A-Za-z_][A-Za-z0-9_']*)\s*(?:<|≤|<=)\s*([A-Za-z_][A-Za-z0-9_']*)\b", rhs):
                order_pairs.append((m.group(1), m.group(2)))
            for m in re.finditer(r"\b([A-Za-z_][A-Za-z0-9_']*)\s*(?:>|≥|>=)\s*([A-Za-z_][A-Za-z0-9_']*)\b", rhs):
                order_pairs.append((m.group(2), m.group(1)))
        for _ in range(2):
            for lo, hi in order_pairs:
                if lo in guards and lo in nat_vars and hi in nat_vars:
                    guards.add(hi)

    return guards


def _is_nat_nonneg_expr(expr: str, nat_vars: Set[str], depth: int = 0) -> bool:
    """Ifadenin dogal sayi (`>= 0`) degerli oldugunu yapisal olarak dogrular."""
    if depth > 6:
        return False
    s = _normalize_expr(expr)
    if not s:
        return False
    if re.fullmatch(r"\d+", s):
        return True
    if s in nat_vars:
        return True
    if any(s.endswith(sfx) for sfx in (".card", ".ncard", ".length", ".size", ".natAbs", ".toNat")):
        return True
    for op in ("+", "*", "^"):
        parts = _split_top_level_binop(s, op)
        if parts and all(_is_nat_nonneg_expr(p, nat_vars, depth + 1) for p in parts):
            return True
    return False


def _is_provably_nonzero(expr: str, guards: Set[str], nat_vars: Set[str], depth: int = 0) -> bool:
    """Payda ifadesinin cebirsel/yapisal olarak sifirdan farkli oldugunu denetler (v1.4)."""
    if depth > 6:
        return False
    s = _normalize_expr(expr)
    if not s:
        return False
    if POS_LITERAL_RE.fullmatch(s):
        return True
    if s in guards:
        return True

    # Ustel ve kombinatorik pozitif fonksiyonlar: Real.exp x, Complex.exp x, Nat.centralBinom k, riemannZeta 10
    if re.match(r"^(?:Real\.exp|Complex\.exp|exp|Nat\.centralBinom|Nat\.factorial)\b", s):
        return True
    if re.match(r"^riemannZeta\s+(?:[2-9]|\d{2,})\b", s):
        return True

    # Karekok: √c, Real.sqrt c, NNReal.sqrt c (c yapisal olarak pozitif/sifirdan farkli sabit veya toplam ise)
    if s.startswith("√"):
        arg = s[1:].strip()
        if _is_provably_nonzero(arg, guards, nat_vars, depth + 1):
            return True
    sqrt_m = re.match(r"^(?:Real\.sqrt|NNReal\.sqrt)\s+(.+)\Z", s)
    if sqrt_m and _is_provably_nonzero(sqrt_m.group(1), guards, nat_vars, depth + 1):
        return True
    gamma_m = re.match(r"^Real\.Gamma\s+(.+)\Z", s)
    if gamma_m:
        g_arg = _normalize_expr(gamma_m.group(1))
        # Pozitif rasyonel sabit argumanlar (orn. 1 / 4, 1 / 2, 3 / 2) icin Gamma > 0
        if POS_LITERAL_RE.fullmatch(g_arg) or re.fullmatch(r"[1-9]\d*\s*/\s*[1-9]\d*", g_arg):
            return True

    # Toplam: `a + b` (her ikisi Nat-nonneg veya pozitif sabit ve en az biri kanitlanabilir pozitifse, orn. `n + 1`, `4 * i + 1`, `1 + √3`)
    add_parts = _split_top_level_binop(s, "+")
    if add_parts:
        all_nonneg = all(
            _is_nat_nonneg_expr(p, nat_vars, depth + 1)
            or NONNEG_LITERAL_RE.fullmatch(_normalize_expr(p))
            or _is_provably_nonzero(p, guards, nat_vars, depth + 1)
            and (
                POS_LITERAL_RE.fullmatch(_normalize_expr(p))
                or _normalize_expr(p).startswith("√")
                or _normalize_expr(p).startswith("Real.sqrt")
            )
            for p in add_parts
        )
        any_pos = any(
            POS_LITERAL_RE.fullmatch(_normalize_expr(p))
            or (_is_nat_nonneg_expr(p, nat_vars, depth + 1) and _is_provably_nonzero(p, guards, nat_vars, depth + 1))
            or _normalize_expr(p).startswith("√")
            for p in add_parts
        )
        if all_nonneg and any_pos:
            return True

    # Carpim: `a * b` sifirdan farklidir <= her carpan sifirdan farklidir
    mul_parts = _split_top_level_binop(s, "*")
    if mul_parts and all(_is_provably_nonzero(p, guards, nat_vars, depth + 1) for p in mul_parts):
        return True

    # Us: `a ^ k` sifirdan farklidir <= taban `a` sifirdan farklidir
    pow_parts = _split_top_level_binop(s, "^")
    if pow_parts and len(pow_parts) == 2 and _is_provably_nonzero(pow_parts[0], guards, nat_vars, depth + 1):
        return True

    return False


def _extract_balanced_atom(text: str, start: int) -> Tuple[str, int]:
    """`start` konumundan baslayarak tek bir atomu ve bitis indeksini cikarir."""
    n = len(text)
    i = start
    while i < n and text[i].isspace():
        i += 1
    if i >= n:
        return "", i
    if text[i] == "(":
        depth = 0
        j = i
        while j < n:
            if text[j] == "(":
                depth += 1
            elif text[j] == ")":
                depth -= 1
                if depth == 0:
                    return text[i : j + 1], j + 1
            j += 1
        return text[i:], n
    if text[i] == "√":
        sub, end_idx = _extract_balanced_atom(text, i + 1)
        return ("√" + sub) if sub else "√", end_idx
    m = re.match(r"↑?[A-Za-z0-9_.']+", text[i:])
    if m:
        return m.group(0), i + m.end()
    return "", i


def _extract_denom_term(text: str, start: int) -> str:
    """`/` sonrasindaki tam payda terimini (fonksiyon uygulamasi `f x` ve us `^ k` dahil) cikarir."""
    atom, idx = _extract_balanced_atom(text, start)
    if not atom:
        return ""
    n = len(text)
    # Eger atom bir fonksiyon/tanimlayici ise (parantezli degil ve sayi degil), ayni satirdaki atomik argumanlarini ekle
    if not atom.startswith("(") and not re.fullmatch(r"\d+(?:\.\d+)?", atom):
        while idx < n:
            j = idx
            while j < n and text[j] in (" ", "\t"):
                j += 1
            if j == idx or j >= n:
                break
            # Operator veya baglayici basliyorsa dur
            if text[j] in "+-*/=<>≤≥≠,;:)]}∧∨↔→|":
                break
            if re.match(r"\b(?:by|where|with|in|atTop|then|else|do)\b", text[j:]):
                break
            arg, next_idx = _extract_balanced_atom(text, j)
            if not arg:
                break
            atom = atom + " " + arg
            idx = next_idx

    # Us (`^ k`) varsa paydaya ekle (Lean'de `^` bolmeden daha siki baglar: `a / b ^ 2 = a / (b ^ 2)`)
    j = idx
    while j < n and text[j] in (" ", "\t"):
        j += 1
    if j < n and text[j] == "^":
        exp_atom, next_idx = _extract_balanced_atom(text, j + 1)
        if exp_atom:
            atom = f"{atom} ^ {exp_atom}"
            idx = next_idx

    return atom


def _extract_div_denominators(header: str) -> List[str]:
    """Imzadaki bolme islemlerinin (bosluklu `a / b` ve bosluksuz `1/n` dahil) paydalarini cikarir."""
    dens: List[str] = []
    # Yorumlar temizlendikten sonra `/\` ve `\/` disindaki `/` bolmedir
    for m in re.finditer(r"(?<![/\\])/(?![/\\])", header):
        # URL veya dosya yolu benzeri kalintilari ele (dizgiler maskeli oldugu icin yalniz kod kalir)
        atom = _extract_denom_term(header, m.end())
        if atom:
            dens.append(atom)
    for m in re.finditer(r"\b(?:Nat\.div|Int\.ediv|Int\.tdiv)\s+", header):
        first, pos = _extract_balanced_atom(header, m.end())
        if first:
            second, _ = _extract_balanced_atom(header, pos)
            if second:
                dens.append(second)
    return dens


def _strip_set_comprehensions(header: str) -> str:
    """`{x : T | P x}` veya `{x | P x}` kume insalarinin icini bosluklar (ust-duzey hipotez degildir)."""
    out = list(header)
    n = len(header)
    i = 0
    while i < n:
        if header[i] == "{":
            depth = 1
            j = i + 1
            has_pipe_at_top = False
            while j < n and depth > 0:
                if header[j] == "{":
                    depth += 1
                elif header[j] == "}":
                    depth -= 1
                elif header[j] == "|" and depth == 1:
                    has_pipe_at_top = True
                j += 1
            if has_pipe_at_top and depth == 0:
                for k in range(i + 1, j - 1):
                    if out[k] != "\n":
                        out[k] = " "
                i = j
                continue
        i += 1
    return "".join(out)


def _find_contradictory_zero_pos_vars(header: str) -> List[str]:
    """Ust-duzey hipotezlerde ayni degisken uzerinde hem `v = 0` hem `v > 0` celiskisini yakalar (v1.4)."""
    top = _strip_set_comprehensions(header)
    # Yalniz sonuc (`:` sonrasi son hedef) oncesindeki hipotez bolumlerini incele
    hyp_parts: List[str] = []
    for m in re.finditer(r"[({\[]([^)}\]]+)[)}\]]", top):
        chunk = m.group(1)
        hyp_parts.append(chunk.split(":", 1)[1] if ":" in chunk else chunk)
    if "→" in top:
        hyp_parts.extend(top.split("→")[:-1])
    if "->" in top:
        hyp_parts.extend(top.split("->")[:-1])

    hyp_text = " ; ".join(hyp_parts)
    # `riemannZeta s = 0` (fonksiyon argumani) ve `s.re = 0` (alan erisimi) elenir:
    # Degiskenden once baska bir tanimlayici/kapali parantez OLMAMALI
    zero_vars: Set[str] = set()
    for m in re.finditer(r"(?<![A-Za-z0-9_.'\)\]])\s*\b([A-Za-z][A-Za-z0-9_]*)\s*=\s*0\b(?!\s*\.)", hyp_text):
        before = hyp_text[: m.start(1)].rstrip()
        if before and re.search(r"[A-Za-z0-9_.'\)\]]\Z", before):
            continue
        zero_vars.add(m.group(1))
    for m in re.finditer(r"\b0\s*=\s*([A-Za-z][A-Za-z0-9_]*)\b(?!\s*\.)", hyp_text):
        after = hyp_text[m.end(1) :].lstrip()
        if after and re.match(r"^[A-Za-z0-9_.'\(\[]", after):
            continue
        zero_vars.add(m.group(1))

    pos_vars: Set[str] = set()
    for pat in (
        r"\b([A-Za-z][A-Za-z0-9_]*)\s*(?:>|≥|>=)\s*[1-9]\d*\b",
        r"\b([A-Za-z][A-Za-z0-9_]*)\s*>\s*0\b",
    ):
        for m in re.finditer(pat, hyp_text):
            before = hyp_text[: m.start(1)].rstrip()
            if before and re.search(r"[A-Za-z0-9_.'\)\]]\Z", before):
                continue
            pos_vars.add(m.group(1))
    for pat in (
        r"\b0\s*<\s*([A-Za-z][A-Za-z0-9_]*)\b(?!\s*\.)",
        r"\b[1-9]\d*\s*(?:<|≤|<=)\s*([A-Za-z][A-Za-z0-9_]*)\b(?!\s*\.)",
    ):
        for m in re.finditer(pat, hyp_text):
            after = hyp_text[m.end(1) :].lstrip()
            if after and re.match(r"^[A-Za-z0-9_.'\(\[]", after):
                continue
            pos_vars.add(m.group(1))

    return sorted(zero_vars & pos_vars)


def _has_nat_subtraction(header: str, nat_vars: Set[str]) -> bool:
    """Imzada gercek Nat cikarmasi (`Nat.sub` veya Nat turunde `-`) olup olmadigini denetler."""
    if re.search(r"\bNat\.sub\b", header):
        return True
    if not nat_vars and not NAT_TYPE_RE.search(header):
        return False
    for m in re.finditer(r"(?<![-:/])\s-\s(?![->])", header):
        lhs_window = header[max(0, m.start() - 45) : m.start()]
        rhs_window = header[m.end() : min(len(header), m.end() + 45)]
        lhs_seg = re.split(r"[=<>≤≥,|↔→]", lhs_window)[-1]
        rhs_seg = re.split(r"[=<>≤≥,|↔→]", rhs_window)[0]
        local = lhs_seg + " " + rhs_seg
        if SIGNED_TYPE_RE.search(local):
            continue
        if re.search(r":\s*(?:ℕ|Nat)\s*\)\s*\Z", lhs_seg.strip()):
            return True
        lhs_tokens = re.findall(r"[A-Za-z_][A-Za-z0-9_.']*", lhs_seg)
        if lhs_tokens:
            last_tok = lhs_tokens[-1]
            if last_tok in nat_vars:
                before_tok = lhs_seg[: lhs_seg.rfind(last_tok)].rstrip()
                prev_word_m = re.search(r"([A-Za-z_][A-Za-z0-9_.']*)\s*\Z", before_tok)
                if not prev_word_m or prev_word_m.group(1) in ("by", "of", "in", "if", "then", "else"):
                    return True
            if any(last_tok.endswith(sfx) for sfx in (".card", ".ncard", ".length", ".size", ".natAbs", ".toNat")):
                return True
    return False


def audit_lean_source(source: str, file_path: str) -> List[AuditRecord]:
    file_sha256 = hashlib.sha256(source.encode("utf-8")).hexdigest()
    clean = strip_lean_comments(source, mask_strings=True)
    records: List[AuditRecord] = []

    # Dosya duzeyi axiom kontrolu (INV-09A)
    for ax_m in re.finditer(r"(?m)^\s*axiom\s+([A-Za-z0-9_.'`«»]+)", clean):
        records.append(
            AuditRecord(
                schema_version=SCHEMA_VERSION,
                file_path=file_path,
                file_sha256=file_sha256,
                decl_kind="axiom",
                decl_name=ax_m.group(1),
                rule_id="INV-09A",
                severity="CRITICAL",
                evidence=ax_m.group(0).strip(),
            )
        )

    # Dosya duzeyi `variable` bildirimlerindeki Fact/Prime/baglayici tiplerini de yakala
    file_level_vars = "\n".join(
        m.group(0) for m in re.finditer(r"(?m)^\s*variable\b[^\n]*", clean)
    )

    for kind, name, header, body in split_declarations(clean):
        effective_header = (file_level_vars + "\n" + header) if file_level_vars else header
        nat_vars, _signed_vars = _extract_binder_types(effective_header)

        # INV-08A: Set.ncard without Finite/Fintype/Finset
        if re.search(r"\b(?:Set\.)?ncard\b", header) and not re.search(
            r"\b(?:Set\.Finite|Finite|Fintype|Finset)\b", effective_header
        ):
            records.append(
                AuditRecord(
                    schema_version=SCHEMA_VERSION,
                    file_path=file_path,
                    file_sha256=file_sha256,
                    decl_kind=kind,
                    decl_name=name,
                    rule_id="INV-08A",
                    severity="HIGH",
                    evidence="ncard without Finite/Fintype guard in header",
                )
            )

        # INV-08B: Type-aware Nat subtraction without ordering guard
        has_order_guard = bool(
            re.search(
                r"(?:≤|≥|<=|>=|<|>|\bNat\.le\b|\bNat\.lt\b|\bNeZero\b|\bPos\b|≠\s*0|!=\s*0|\.Composite\b|\.Prime\b|\bNat\.Prime\b)",
                effective_header,
            )
        )
        if _has_nat_subtraction(header, nat_vars) and not has_order_guard:
            records.append(
                AuditRecord(
                    schema_version=SCHEMA_VERSION,
                    file_path=file_path,
                    file_sha256=file_sha256,
                    decl_kind=kind,
                    decl_name=name,
                    rule_id="INV-08B",
                    severity="MEDIUM",
                    evidence="Nat subtraction without <= / < / NeZero / Prime / Composite guard",
                )
            )

        # INV-08C: sInf / sSup without Nonempty / Bdd*
        if re.search(r"\b(?:sInf|sSup)\b", header) and not re.search(
            r"\b(?:Nonempty|BddBelow|BddAbove)\b", effective_header
        ):
            records.append(
                AuditRecord(
                    schema_version=SCHEMA_VERSION,
                    file_path=file_path,
                    file_sha256=file_sha256,
                    decl_kind=kind,
                    decl_name=name,
                    rule_id="INV-08C",
                    severity="HIGH",
                    evidence="sInf/sSup without Nonempty or BddAbove/BddBelow guard",
                )
            )

        # INV-08D (v1.4): Contradictory numeric hypotheses or False premise
        if re.search(r"\(\s*[A-Za-z0-9_]+\s*:\s*False\s*\)", header):
            records.append(
                AuditRecord(
                    schema_version=SCHEMA_VERSION,
                    file_path=file_path,
                    file_sha256=file_sha256,
                    decl_kind=kind,
                    decl_name=name,
                    rule_id="INV-08D",
                    severity="CRITICAL",
                    evidence="Explicit False hypothesis in signature",
                )
            )
        else:
            contradictions = _find_contradictory_zero_pos_vars(header)
            if contradictions:
                records.append(
                    AuditRecord(
                        schema_version=SCHEMA_VERSION,
                        file_path=file_path,
                        file_sha256=file_sha256,
                        decl_kind=kind,
                        decl_name=name,
                        rule_id="INV-08D",
                        severity="CRITICAL",
                        evidence=f"Contradictory zero/positive constraints on: {', '.join(contradictions)}",
                    )
                )

        # INV-08E (v1.4): Denominator-aware + structurally closed unguarded division check
        dens = _extract_div_denominators(header)
        if dens:
            guards = _extract_nonzero_guards(effective_header, nat_vars)
            unguarded: List[str] = []
            for den in dens:
                d_norm = _normalize_expr(den)
                if not d_norm or _is_provably_nonzero(d_norm, guards, nat_vars):
                    continue
                if d_norm not in unguarded:
                    unguarded.append(d_norm)
            if unguarded:
                records.append(
                    AuditRecord(
                        schema_version=SCHEMA_VERSION,
                        file_path=file_path,
                        file_sha256=file_sha256,
                        decl_kind=kind,
                        decl_name=name,
                        rule_id="INV-08E",
                        severity="HIGH",
                        evidence=f"Unguarded division denominator(s): {', '.join(unguarded)} (div-by-zero junk-value risk)",
                    )
                )

        # INV-09A: sorry / admit / native_decide
        bad_tactics = re.findall(r"\b(sorry|admit|native_decide)\b", body)
        if bad_tactics:
            records.append(
                AuditRecord(
                    schema_version=SCHEMA_VERSION,
                    file_path=file_path,
                    file_sha256=file_sha256,
                    decl_kind=kind,
                    decl_name=name,
                    rule_id="INV-09A",
                    severity="CRITICAL",
                    evidence=f"Untrusted tactic(s): {', '.join(sorted(set(bad_tactics)))}",
                )
            )

        # INV-09B: finite decide-only proof flag
        if re.fullmatch(r"by\s+decide\s*", body):
            records.append(
                AuditRecord(
                    schema_version=SCHEMA_VERSION,
                    file_path=file_path,
                    file_sha256=file_sha256,
                    decl_kind=kind,
                    decl_name=name,
                    rule_id="INV-09B",
                    severity="INFO_FINITE_CHECK",
                    evidence="Body is solely `by decide` (finite check; not a general proof unless domain is finite)",
                )
            )

    return records


def main(argv: List[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Audit Lean 4 files for INV-08/INV-09 issues (v1.4).")
    parser.add_argument("paths", nargs="+", type=Path, help="Lean files or directories to scan")
    parser.add_argument("--jsonl-out", type=Path, default=None, help="Optional JSONL ledger output path")
    parser.add_argument("--fail-on-critical", action="store_true", help="Exit 2 if CRITICAL found")
    args = parser.parse_args(argv)

    lean_files: List[Path] = []
    for p in args.paths:
        if p.is_dir():
            lean_files.extend(sorted(p.rglob("*.lean")))
        elif p.is_file():
            lean_files.append(p)

    all_records: List[AuditRecord] = []
    for lf in lean_files:
        text = lf.read_text(encoding="utf-8")
        all_records.extend(audit_lean_source(text, str(lf)))

    lines = [json.dumps(asdict(r), ensure_ascii=False) for r in all_records]
    if args.jsonl_out is not None:
        args.jsonl_out.parent.mkdir(parents=True, exist_ok=True)
        args.jsonl_out.write_text("\n".join(lines) + ("\n" if lines else ""), encoding="utf-8")
    else:
        for line in lines:
            print(line)

    if args.fail_on_critical and any(r.severity == "CRITICAL" for r in all_records):
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
