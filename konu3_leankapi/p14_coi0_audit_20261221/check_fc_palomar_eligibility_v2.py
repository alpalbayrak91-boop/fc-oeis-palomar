#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""COI=0 Formal-Conjectures & Palomar v0.4 Eligibility Scanner (v2).

Fixes two false-positive root causes uncovered during FLEX-202612150336-2A4D51:
1. In google-deepmind/formal-conjectures, externally proved theorems keep `:= by sorry`
   in the file body while adding `@[formal_proof using lean4 at "..."]`. A naive
   `sorry`-only scanner falsely classifies solved declarations (such as
   `SmithNumber.mcdaniel_infinitely_many_smith_numbers` via PALOMAR-2026-12-04-000053
   and `Erdos131.erdos_131.variants.elrss` via PALOMAR-2026-12-13-000011) as unported.
2. In Palomar v0.4 (`PalomarSubmission`), `external_kernels` inside `comparator.json`
   is rejected as an illegal submitter field (`scripts/verify-comparator.sh`).
"""
from __future__ import annotations

import json
import re
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, List, Optional

ATTR_FORMAL_PROOF_RE = re.compile(
    r"@\[[^\]]*\bformal_proof\b[^\]]*?at\s+\"([^\"]+)\"[^\]]*\]",
    re.DOTALL,
)
ATTR_CATEGORY_RE = re.compile(r"@\[[^\]]*\bcategory\s+([^,\]]+)")
DECL_RE = re.compile(r"^\s*(?:noncomputable\s+)?(?:theorem|lemma)\s+([^\s:({]+)", re.MULTILINE)


@dataclass(frozen=True)
class UpstreamDeclarationStatus:
    name: str
    category: Optional[str]
    formal_proof_urls: tuple[str, ...]
    has_sorry_body: bool

    @property
    def eligible_for_new_external_proof(self) -> bool:
        return self.has_sorry_body and len(self.formal_proof_urls) == 0


def strip_block_and_line_comments_keep_attrs(lean_text: str) -> str:
    """Strip `/-- ... -/`, `/- ... -/` comments and `-- ...` line comments."""
    out: List[str] = []
    i = 0
    n = len(lean_text)
    depth = 0
    while i < n:
        if depth == 0 and lean_text.startswith("--", i):
            nl = lean_text.find("\n", i + 2)
            if nl < 0:
                break
            out.append("\n")
            i = nl + 1
        elif lean_text.startswith(" global_never_matches ", i):
            i += 1
        elif lean_text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth > 0 and lean_text.startswith("-/", i):
            depth -= 1
            i += 2
        else:
            if depth == 0:
                out.append(lean_text[i])
            elif lean_text[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)


def parse_fc_declarations(lean_text: str) -> List[UpstreamDeclarationStatus]:
    cleaned = strip_block_and_line_comments_keep_attrs(lean_text)
    matches = list(DECL_RE.finditer(cleaned))
    results: List[UpstreamDeclarationStatus] = []
    prev_end = 0
    for idx, m in enumerate(matches):
        name = m.group(1)
        header_window = cleaned[prev_end : m.start()]
        next_start = matches[idx + 1].start() if idx + 1 < len(matches) else len(cleaned)
        # Separate next declaration's attributes from current declaration's body:
        body_slice = cleaned[m.end() : next_start]
        # Trim trailing `@[...]` blocks that belong to the next declaration.
        next_attr_pos = body_slice.rfind("\n@[")
        while next_attr_pos != -1:
            tail = body_slice[next_attr_pos:].strip()
            if tail.startswith("@[") and ":=" not in tail:
                body_slice = body_slice[:next_attr_pos]
                next_attr_pos = body_slice.rfind("\n@[")
            else:
                break
        fp_urls = tuple(ATTR_FORMAL_PROOF_RE.findall(header_window))
        cats = ATTR_CATEGORY_RE.findall(header_window)
        cat = cats[-1].strip() if cats else None
        has_sorry = bool(re.search(r"\bsorry\b", body_slice))
        results.append(
            UpstreamDeclarationStatus(
                name=name,
                category=cat,
                formal_proof_urls=fp_urls,
                has_sorry_body=has_sorry,
            )
        )
        prev_end = m.end() + len(body_slice)
    return results


def check_palomar_comparator_config(config_path: Path) -> Dict[str, object]:
    data = json.loads(config_path.read_text(encoding="utf-8"))
    issues: List[str] = []
    if not isinstance(data, dict):
        return {"ok": False, "issues": ["comparator.json must be a JSON object"]}
    if "external_kernels" in data:
        issues.append("external_kernels is not a submitter field; PalomarSubmission rejects it")
    for req in ("challenge_module", "solution_module", "theorem_names", "permitted_axioms"):
        if req not in data:
            issues.append(f"missing required field: {req}")
    allowed_axioms = {"propext", "Quot.sound", "Classical.choice"}
    axioms = set(data.get("permitted_axioms", []) or [])
    if not axioms.issubset(allowed_axioms):
        issues.append(f"unexpected axioms: {sorted(axioms - allowed_axioms)}")
    return {"ok": len(issues) == 0, "issues": issues, "theorem_names": data.get("theorem_names", [])}
