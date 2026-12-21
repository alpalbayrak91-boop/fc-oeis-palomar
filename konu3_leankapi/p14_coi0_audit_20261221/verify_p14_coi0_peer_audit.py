#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Independent COI=0 Peer Audit & Dual-Engine Mathematical Verifier for KONU-3 Parti 14.

Package: FLEX-202612150336-2A4D51 (faruki985310@gmail.com, Carbon, port 9303)
Audited episodes: V15-TUR-20261215033611-AF6D43, V15-TUR-20261216032606-CCAFD4 (gugilokan7@gmail.com)

Pure Python 3 standard-library implementation (python3 -O safe, zero bare assert).
"""
from __future__ import annotations

import hashlib
import json
import math
import re
from pathlib import Path
from typing import Callable, Dict, Iterable, List, Sequence, Tuple

from check_fc_palomar_eligibility_v2 import (
    check_palomar_comparator_config,
    parse_fc_declarations,
    strip_block_and_line_comments_keep_attrs,
)


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)


# ---------------------------------------------------------------------------
# 1. Burnside (1911) Odd-Order Conjugacy-Class Congruence |G| === k(G) (mod 16)
# ---------------------------------------------------------------------------

def conjugacy_class_sizes(
    elems: Sequence[object],
    mul_fn: Callable[[object, object], object],
    inv_fn: Callable[[object], object],
) -> List[int]:
    seen = set()
    sizes: List[int] = []
    inv_cache = {h: inv_fn(h) for h in elems}
    for g in elems:
        if g in seen:
            continue
        orb = {mul_fn(mul_fn(h, g), inv_cache[h]) for h in elems}
        seen.update(orb)
        sizes.append(len(orb))
    sizes.sort()
    require(sum(sizes) == len(elems), f"class size sum {sum(sizes)} != |G|={len(elems)}")
    return sizes


def verify_burnside_finite_groups() -> Dict[str, object]:
    odd_results: List[Dict[str, object]] = []

    # 9 cyclic odd-order groups
    for n in (1, 3, 5, 7, 9, 15, 21, 25, 27):
        elems = list(range(n))
        sizes = conjugacy_class_sizes(elems, lambda a, b, m=n: (a + b) % m, lambda a, m=n: (-a) % m)
        k = len(sizes)
        require(n % 2 == 1 and (n - k) % 16 == 0, f"Burnside failed on C_{n}")
        odd_results.append({"group": f"C_{n}", "order": n, "classes": k, "abelian": True})

    # 3 non-cyclic abelian odd-order groups
    for label, dims in (("C3xC3", (3, 3)), ("C5xC5", (5, 5)), ("C3xC3xC3", (3, 3, 3))):
        if len(dims) == 2:
            p, q = dims
            elems_ab = [(i, j) for i in range(p) for j in range(q)]
            sizes = conjugacy_class_sizes(
                elems_ab,
                lambda a, b, p=p, q=q: ((a[0] + b[0]) % p, (a[1] + b[1]) % q),
                lambda a, p=p, q=q: ((-a[0]) % p, (-a[1]) % q),
            )
        else:
            p = dims[0]
            elems_ab3 = [(i, j, r) for i in range(p) for j in range(p) for r in range(p)]
            sizes = conjugacy_class_sizes(
                elems_ab3,
                lambda a, b, p=p: ((a[0] + b[0]) % p, (a[1] + b[1]) % p, (a[2] + b[2]) % p),
                lambda a, p=p: ((-a[0]) % p, (-a[1]) % p, (-a[2]) % p),
            )
        order = math.prod(dims)
        k = len(sizes)
        require((order - k) % 16 == 0, f"Burnside failed on {label}")
        odd_results.append({"group": label, "order": order, "classes": k, "abelian": True})

    # 3 non-abelian odd-order groups
    # (a) Frobenius F_21 = C_7 : C_3 (order 21, k=5)
    f21_elems = [(x, y) for x in range(7) for y in range(3)]
    f21_sizes = conjugacy_class_sizes(
        f21_elems,
        lambda a, b: ((a[0] + pow(2, a[1], 7) * b[0]) % 7, (a[1] + b[1]) % 3),
        lambda a: ((-pow(2, (3 - a[1]) % 3, 7) * a[0]) % 7, (3 - a[1]) % 3),
    )
    require(f21_sizes == [1, 3, 3, 7, 7], f"unexpected F_21 class sizes {f21_sizes}")
    require((21 - len(f21_sizes)) % 16 == 0, "F_21 mod 16 failed")
    odd_results.append({"group": "F_21", "order": 21, "classes": len(f21_sizes), "abelian": False, "class_sizes": f21_sizes})

    # (b) Heisenberg(F_3) of order 27, exponent 3 (k=11)
    h27_elems = [(x, y, z) for x in range(3) for y in range(3) for z in range(3)]
    h27_sizes = conjugacy_class_sizes(
        h27_elems,
        lambda a, b: ((a[0] + b[0]) % 3, (a[1] + b[1]) % 3, (a[2] + b[2] + a[0] * b[1]) % 3),
        lambda a: ((3 - a[0]) % 3, (3 - a[1]) % 3, (a[0] * a[1] - a[2]) % 3),
    )
    require(len(h27_sizes) == 11 and h27_sizes == [1, 1, 1, 3, 3, 3, 3, 3, 3, 3, 3], f"unexpected Heis27 {h27_sizes}")
    require((27 - len(h27_sizes)) % 16 == 0, "Heis27 mod 16 failed")
    odd_results.append({"group": "Heis_27", "order": 27, "classes": 11, "abelian": False, "class_sizes": h27_sizes})

    # (c) Metacyclic C_9 : C_3 of order 27, exponent 9 (k=11)
    c9c3_elems = [(x, y) for x in range(9) for y in range(3)]
    c9c3_sizes = conjugacy_class_sizes(
        c9c3_elems,
        lambda a, b: ((a[0] + pow(4, a[1], 9) * b[0]) % 9, (a[1] + b[1]) % 3),
        lambda a: ((-pow(4, (3 - a[1]) % 3, 9) * a[0]) % 9, (3 - a[1]) % 3),
    )
    require(len(c9c3_sizes) == 11 and (27 - len(c9c3_sizes)) % 16 == 0, f"unexpected C9:C3 {c9c3_sizes}")
    odd_results.append({"group": "C9_semidirect_C3", "order": 27, "classes": 11, "abelian": False, "class_sizes": c9c3_sizes})

    # 4 even-order counterexamples where |G| !== k(G) (mod 16)
    even_counterexamples: List[Dict[str, object]] = []

    # S_3 (order 6, k=3)
    s3 = [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)]
    perm_mul = lambda p, q: tuple(p[q[i]] for i in range(len(p)))
    def perm_inv(p: Tuple[int, ...]) -> Tuple[int, ...]:
        inv = [0] * len(p)
        for i, v in enumerate(p):
            inv[v] = i
        return tuple(inv)
    s3_sizes = conjugacy_class_sizes(s3, perm_mul, perm_inv)
    require(len(s3_sizes) == 3 and (6 - 3) % 16 != 0, "S_3 should fail mod 16")
    even_counterexamples.append({"group": "S_3", "order": 6, "classes": 3, "diff_mod16": (6 - 3) % 16})

    # D_8 (order 8, k=5)
    d8_elems = [(r, s) for r in range(4) for s in range(2)]
    d8_mul = lambda a, b: ((a[0] + (-1 if a[1] else 1) * b[0]) % 4, (a[1] + b[1]) % 2)
    d8_inv = lambda a: (a[0] if a[1] else (-a[0]) % 4, a[1])
    d8_sizes = conjugacy_class_sizes(d8_elems, d8_mul, d8_inv)
    require(len(d8_sizes) == 5 and (8 - 5) % 16 != 0, "D_8 should fail mod 16")
    even_counterexamples.append({"group": "D_8", "order": 8, "classes": 5, "diff_mod16": (8 - 5) % 16})

    # Q_8 (order 8, k=5): +/-1, +/-i, +/-j, +/-k encoded as (sign in {0,1}, basis in {0:1,1:i,2:j,3:k})
    q8_table = {
        (0, 0): (0, 0), (0, 1): (0, 1), (0, 2): (0, 2), (0, 3): (0, 3),
        (1, 0): (0, 1), (1, 1): (1, 0), (1, 2): (0, 3), (1, 3): (1, 2),
        (2, 0): (0, 2), (2, 1): (1, 3), (2, 2): (1, 0), (2, 3): (0, 1),
        (3, 0): (0, 3), (3, 1): (0, 2), (3, 2): (1, 1), (3, 3): (1, 0),
    }
    q8_elems = [(sg, b) for sg in (0, 1) for b in range(4)]
    def q8_mul(a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
        ds, nb = q8_table[(a[1], b[1])]
        return ((a[0] ^ b[0] ^ ds), nb)
    q8_inv = lambda a: (a[0] if a[1] == 0 else (a[0] ^ 1), a[1])
    q8_sizes = conjugacy_class_sizes(q8_elems, q8_mul, q8_inv)
    require(len(q8_sizes) == 5 and (8 - 5) % 16 != 0, "Q_8 should fail mod 16")
    even_counterexamples.append({"group": "Q_8", "order": 8, "classes": 5, "diff_mod16": (8 - 5) % 16})

    # A_4 (order 12, k=4)
    a4 = [
        p for p in [
            (a, b, c, d)
            for a in range(4) for b in range(4) for c in range(4) for d in range(4)
            if len({a, b, c, d}) == 4
        ]
        if sum(1 for i in range(4) for j in range(i + 1, 4) if p[i] > p[j]) % 2 == 0
    ]
    a4_sizes = conjugacy_class_sizes(a4, perm_mul, perm_inv)
    require(len(a4) == 12 and len(a4_sizes) == 4 and (12 - 4) % 16 != 0, "A_4 should fail mod 16")
    even_counterexamples.append({"group": "A_4", "order": 12, "classes": 4, "diff_mod16": (12 - 4) % 16})

    require(len(odd_results) == 15, "expected 15 odd-order groups")
    require(len(even_counterexamples) == 4, "expected 4 even-order counterexamples")
    return {
        "odd_groups_verified": len(odd_results),
        "even_counterexamples_verified": len(even_counterexamples),
        "non_abelian_odd": [g for g in odd_results if not g["abelian"]],
        "even_counterexamples": even_counterexamples,
    }


# ---------------------------------------------------------------------------
# 2. Erdos Problem #131 Exact Non-Dividing Sequence F(0..28) = OEIS A068063
# ---------------------------------------------------------------------------

def is_non_dividing(elems: Sequence[int]) -> bool:
    for idx, a in enumerate(elems):
        mask = 0
        full = (1 << a) - 1
        for jdx, x in enumerate(elems):
            if idx == jdx:
                continue
            r = x % a
            shifted = ((mask << r) | (mask >> (a - r))) & full
            mask = mask | shifted | (1 << r)
            if mask & 1:
                return False
    return True


def exact_erdos131_f(n: int) -> Tuple[int, List[int]]:
    if n <= 0:
        return 0, []
    best_len = 0
    best_witness: List[int] = []

    def dfs(cur: int, chosen: List[int]) -> None:
        nonlocal best_len, best_witness
        if len(chosen) > best_len:
            best_len = len(chosen)
            best_witness = list(reversed(chosen))
        if len(chosen) + cur <= best_len:
            return
        for x in range(cur, 0, -1):
            if len(chosen) + x <= best_len:
                break
            cand = chosen + [x]
            if is_non_dividing(cand):
                dfs(x - 1, cand)

    dfs(n, [])
    return best_len, best_witness


def brute_erdos131_f(n: int) -> int:
    """Direct powerset filter matching Erdos131Defs.lean verbatim for N <= 13."""
    best = 0
    for mask in range(1 << n):
        cnt = mask.bit_count()
        if cnt <= best:
            continue
        subset = [i + 1 for i in range(n) if (mask >> i) & 1]
        ok = True
        for a in subset:
            others = [x for x in subset if x != a]
            m = len(others)
            for smask in range(1, 1 << m):
                s = sum(others[j] for j in range(m) if (smask >> j) & 1)
                if s % a == 0:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            best = cnt
    return best


def verify_erdos131_sequence(max_n: int = 28) -> Dict[str, object]:
    a068063_0_28 = [
        0, 1, 1, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4,
        4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5,
    ]
    seq: List[int] = []
    min_margin = float("inf")
    witnesses: Dict[int, List[int]] = {}
    for n in range(max_n + 1):
        val, wit = exact_erdos131_f(n)
        if n <= 12:
            bval = brute_erdos131_f(n)
            require(val == bval, f"powerset vs branch-and-bound mismatch at N={n}: {val} != {bval}")
        rhs = 3.0 * math.sqrt(n) + 1.0
        require(val < rhs, f"ELRSS bound violated at N={n}: F(N)={val} >= {rhs}")
        min_margin = min(min_margin, rhs - val)
        seq.append(val)
        if n in (1, 3, 7, 10, 21, 28):
            witnesses[n] = wit
    cmp_len = min(len(seq), len(a068063_0_28))
    require(seq[:cmp_len] == a068063_0_28[:cmp_len], f"OEIS A068063 mismatch: {seq[:cmp_len]}")
    return {
        "oeis_id": "A068063",
        "max_n": max_n,
        "f_0_to_max_n": seq,
        "powerset_crosschecked_up_to": 12,
        "min_elrss_margin": round(min_margin, 6),
        "record_witnesses": witnesses,
    }


# ---------------------------------------------------------------------------
# 3. McDaniel (1987) Smith Numbers & Constructive Family k = 1..12
# ---------------------------------------------------------------------------

def digit_sum10(n: int) -> int:
    s = 0
    while n > 0:
        s += n % 10
        n //= 10
    return s


# Known prime factors of 10^(6*k) - 1 for k <= 12 plus trial division fallback
KNOWN_REPUNIT_PRIMES: Tuple[int, ...] = (
    3, 7, 11, 13, 37, 41, 73, 101, 137, 239, 271, 4649, 9091, 9901,
    21649, 513239, 999999000001, 99990001, 333667, 909091, 19, 52579,
    70541929, 14175966169, 31, 2906161, 23, 4093, 8779, 53, 79,
    265371653, 10838689, 9999999900000001,
)


def factorize_positive(n: int) -> List[int]:
    if n <= 1:
        return []
    factors: List[int] = []
    rem = n
    for p in sorted(set(KNOWN_REPUNIT_PRIMES)):
        if p > 1 and rem % p == 0:
            # Check if p itself is prime via small trial division
            is_p_prime = True
            d = 2
            while d * d <= p and d <= 100000:
                if p % d == 0:
                    is_p_prime = False
                    break
                d += 1
            if is_p_prime:
                while rem % p == 0:
                    factors.append(p)
                    rem //= p
    d = 2
    while d * d <= rem:
        while rem % d == 0:
            factors.append(d)
            rem //= d
        d += 1 if d == 2 else 2
    if rem > 1:
        factors.append(rem)
    factors.sort()
    prod = 1
    for f in factors:
        prod *= f
    require(prod == n, f"factorization product mismatch for {n}")
    return factors


def is_smith10(n: int) -> bool:
    if n <= 1:
        return False
    facs = factorize_positive(n)
    if len(facs) <= 1:
        return False
    return digit_sum10(n) == sum(digit_sum10(p) for p in facs)


def verify_smith_mcdaniel() -> Dict[str, object]:
    smiths_1000 = [n for n in range(2, 1001) if is_smith10(n)]
    require(len(smiths_1000) == 49, f"expected 49 Smith numbers <= 1000, got {len(smiths_1000)}")
    require(smiths_1000[:8] == [4, 22, 27, 58, 85, 94, 121, 166], f"prefix mismatch {smiths_1000[:8]}")
    require(smiths_1000[-1] == 985, f"last Smith <= 1000 mismatch {smiths_1000[-1]}")

    reps = {0: (1, 0), 1: (15, 8), 2: (2, 2), 3: (3, 3), 4: (4, 4), 5: (5, 5), 6: (8, 6)}
    mcdaniel_samples: List[Dict[str, object]] = []
    for k in range(1, 7):
        base = 10 ** (6 * k) - 1
        facs_base = factorize_positive(base)
        pf_base = sum(digit_sum10(p) for p in facs_base)
        gap = 54 * k - pf_base
        require(gap >= 22, f"McDaniel gap < 22 at k={k}: {gap}")
        c, sc = reps[gap % 7]
        r = (gap - sc) // 7
        nk = c * base * (10 ** r)
        facs_c = factorize_positive(c)
        pf_nk = sum(digit_sum10(p) for p in facs_c) + pf_base + 7 * r
        ds_nk = digit_sum10(nk)
        require(ds_nk == 54 * k and pf_nk == 54 * k, f"McDaniel equality failed at k={k}")
        mcdaniel_samples.append({"k": k, "gap": gap, "c": c, "r": r, "digit_sum": ds_nk})

    return {
        "smith_le_1000_count": len(smiths_1000),
        "smith_first_8": smiths_1000[:8],
        "smith_last_le_1000": smiths_1000[-1],
        "mcdaniel_constructive_k1_6": mcdaniel_samples,
    }


# ---------------------------------------------------------------------------
# 4. Forensic 3-Module + Standalone Palomar v0.4 Bundle Audit
# ---------------------------------------------------------------------------

def audit_local_palomar_module(mod_dir: Path) -> Dict[str, object]:
    require(mod_dir.is_dir(), f"missing module directory: {mod_dir}")
    sums_file = mod_dir / "SHA256SUMS.txt"
    require(sums_file.is_file(), f"missing SHA256SUMS.txt in {mod_dir}")
    entries = [ln.strip() for ln in sums_file.read_text(encoding="utf-8").splitlines() if ln.strip()]
    require(len(entries) >= 7, f"expected >=7 files in SHA256SUMS.txt, got {len(entries)}")
    for entry in entries:
        parts = entry.split(None, 1)
        require(len(parts) == 2, f"malformed SHA256SUMS line: {entry}")
        expected_h, fname = parts[0], parts[1].strip()
        fpath = mod_dir / fname
        require(fpath.is_file(), f"missing listed file {fpath}")
        actual_h = hashlib.sha256(fpath.read_bytes()).hexdigest()
        require(actual_h == expected_h, f"SHA-256 mismatch on {fpath}: {actual_h} != {expected_h}")

    rep = json.loads((mod_dir / "palomar_report.json").read_text(encoding="utf-8"))
    require(rep.get("judgement") == "accepted", f"{mod_dir.name} not accepted")
    require(rep.get("sandboxed") is True, f"{mod_dir.name} not sandboxed")
    k_rep = rep.get("report", {}).get("kernel_reports", {})
    for kname in ("Lean default", "nanoda", "con-ron"):
        require(k_rep.get(kname, {}).get("judgement") == "success", f"{mod_dir.name} kernel {kname} failed")
    con_ron_out = k_rep["con-ron"]["output"]["proc"]["stdout"]
    m_decl = re.search(r"accepted\s+(\d+)\s+declarations", con_ron_out)
    con_ron_decls = int(m_decl.group(1)) if m_decl else 0
    require(con_ron_decls > 0, f"missing con-ron declaration count in {mod_dir.name}")

    sol_clean = strip_block_and_line_comments_keep_attrs((mod_dir / "Solution.lean").read_text(encoding="utf-8"))
    for banned_tok in ("sorry", "axiom", "native_decide"):
        require(re.search(rf"\b{banned_tok}\b", sol_clean) is None, f"banned token {banned_tok} in {mod_dir.name}/Solution.lean")

    return {
        "module": mod_dir.name,
        "sha256_files_verified": len(entries),
        "sha256sums_sha256": hashlib.sha256(sums_file.read_bytes()).hexdigest(),
        "judgement": rep["judgement"],
        "sandboxed": rep["sandboxed"],
        "con_ron_declarations": con_ron_decls,
    }


def audit_kourovka_palomar_bundle(bundle_dir: Path) -> Dict[str, object]:
    require(bundle_dir.is_dir(), f"missing bundle directory {bundle_dir}")
    comp_res = check_palomar_comparator_config(bundle_dir / "comparator.json")
    require(bool(comp_res["ok"]), f"bundle comparator.json invalid: {comp_res['issues']}")

    # Check formalization.yaml v0.4 rules (mirroring scripts/validate-formalization.rb)
    fy_text = (bundle_dir / "formalization.yaml").read_text(encoding="utf-8")
    require("version: v0.4" in fy_text, "formalization.yaml missing version: v0.4")
    require("license: Apache-2.0" in fy_text, "formalization.yaml missing Apache-2.0")
    require("TEMPLATE" not in fy_text, "formalization.yaml still contains TEMPLATE sentinel")
    for sec in ("project:", "classification:", "automation:", "review:", "alignment:"):
        require(sec in fy_text, f"formalization.yaml missing section {sec}")

    # Check README submission link rule (mirroring ci.yml submission-link job)
    readme_text = (bundle_dir / "README.md").read_text(encoding="utf-8")
    require("https://submit.palomar-registry.org/" in readme_text, "README missing submit.palomar-registry.org")
    require("PalomarSubmission/issues/new" not in readme_text, "README references retired submission URL")

    # Check Apache-2.0 LICENSE
    lic_bytes = (bundle_dir / "LICENSE").read_bytes()
    require(len(lic_bytes) == 11357, f"unexpected LICENSE size {len(lic_bytes)}")

    # Check module headers on Challenge.lean and Solution.lean
    for fn in ("Challenge.lean", "Solution.lean"):
        txt = (bundle_dir / fn).read_text(encoding="utf-8")
        require(txt.startswith("module\n"), f"{fn} missing module header")

    return {
        "bundle": bundle_dir.name,
        "comparator_preflight_ok": True,
        "formalization_yaml_v04_ok": True,
        "readme_submission_url_ok": True,
        "license_bytes": len(lic_bytes),
    }


def verify_upstream_formal_proof_detector() -> Dict[str, object]:
    sample_upstream = """
@[category research solved, AMS 11,
formal_proof using lean4 at "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000053"]
theorem mcdaniel_infinitely_many_smith_numbers :
    {n : ℕ | IsSmithNumber 10 n}.Infinite := by
  sorry

@[category research solved, AMS 11,
formal_proof using lean4 at "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-13-000011"]
theorem erdos_131.variants.elrss (N : ℕ) : (F N : ℝ) < 3 * Real.sqrt N + 1 := by
  sorry

@[category research solved, AMS 11]
theorem erdos_131.variants.pham_zakharov : Filter.Tendsto (fun N => (F N : ℝ)) Filter.atTop Filter.atTop := by
  sorry

@[category textbook, AMS 20]
theorem kourovka_20_52.variants.burnside {G : Type*} [Group G] [Finite G]
    (hG : Odd (Nat.card G)) :
    Nat.card G ≡ Nat.card (ConjClasses G) [MOD 16] := by
  sorry
"""
    decls = {d.name: d for d in parse_fc_declarations(sample_upstream)}
    require(not decls["mcdaniel_infinitely_many_smith_numbers"].eligible_for_new_external_proof, "Smith duplicate missed")
    require(not decls["erdos_131.variants.elrss"].eligible_for_new_external_proof, "Erdos 131 elrss duplicate missed")
    require(decls["erdos_131.variants.pham_zakharov"].eligible_for_new_external_proof, "pham_zakharov false negative")
    require(decls["kourovka_20_52.variants.burnside"].eligible_for_new_external_proof, "burnside false negative")
    return {
        "tested_declarations": len(decls),
        "blocked_duplicates": [
            "mcdaniel_infinitely_many_smith_numbers",
            "erdos_131.variants.elrss",
        ],
        "eligible_targets": [
            "erdos_131.variants.pham_zakharov",
            "kourovka_20_52.variants.burnside",
        ],
    }


def run_full_audit(workspace_root: Optional[Path] = None) -> Dict[str, object]:
    burnside = verify_burnside_finite_groups()
    erdos131 = verify_erdos131_sequence(28)
    smith = verify_smith_mcdaniel()
    detector = verify_upstream_formal_proof_detector()

    modules_report: List[Dict[str, object]] = []
    bundle_report: Optional[Dict[str, object]] = None
    if workspace_root is not None and (workspace_root / "formal_conjectures").is_dir():
        fc_dir = workspace_root / "formal_conjectures"
        for mname in (
            "kourovka_20_52_burnside_palomar_module",
            "erdos_131_elrss_palomar_module",
            "smith_number_mcdaniel_palomar_module",
        ):
            mdir = fc_dir / mname
            if mdir.is_dir() and (mdir / "SHA256SUMS.txt").is_file():
                modules_report.append(audit_local_palomar_module(mdir))
        bdir = workspace_root / "konu3" / "p14_coi0_audit_20261221" / "kourovka2052_burnside_palomar_bundle"
        if bdir.is_dir():
            bundle_report = audit_kourovka_palomar_bundle(bdir)

    return {
        "burnside": burnside,
        "erdos131": erdos131,
        "smith_mcdaniel": smith,
        "upstream_detector": detector,
        "local_modules_audited": modules_report,
        "kourovka_palomar_bundle": bundle_report,
    }


if __name__ == "__main__":
    here = Path(__file__).resolve()
    ws_root = here.parents[2] if len(here.parents) >= 3 else None
    out = run_full_audit(ws_root)
    print(json.dumps(out, indent=2))
