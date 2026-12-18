#!/usr/bin/env python3
"""Repository unittest suite for OeisPalomar/Erdos778CliqueStar (9 solved variants of Erdos #778).

Zero ast.Assert (safe under python3 -O) and zero ASCII-36 symbols.
"""

from __future__ import annotations

import ast
import functools
import itertools
import json
import re
import unittest
from pathlib import Path

import yaml

REPO_ROOT = Path(__file__).resolve().parent.parent
MOD_DIR = REPO_ROOT / "OeisPalomar" / "Erdos778CliqueStar"

EXPECTED_THEOREMS = [
    "Erdos778.erdos_778.variants.clique_succ",
    "Erdos778.erdos_778.variants.clique_add_three",
    "Erdos778.erdos_778.variants.clique_add_three_all",
    "Erdos778.erdos_778.variants.clique_le_six_iff",
    "Erdos778.erdos_778.variants.clique_density",
    "Erdos778.erdos_778.variants.star_succ",
    "Erdos778.erdos_778.variants.star_density",
    "Erdos778.erdos_778.variants.star_four_five_six",
    "Erdos778.erdos_778.variants.star_le_six_iff",
]

EXPECTED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}


def strip_lean_comments(text: str) -> str:
    no_block = re.sub(r"/-.*?-\/", " ", text, flags=re.DOTALL)
    out_lines = []
    for line in no_block.splitlines():
        idx = line.find("--")
        out_lines.append(line if idx < 0 else line[:idx])
    return "\n".join(out_lines)


def edges_kn(n: int) -> list[tuple[int, int]]:
    return [(i, j) for i in range(n) for j in range(i + 1, n)]


def clique_num_mask(n: int, edge_mask: int, edge_list: list[tuple[int, int]]) -> int:
    adj = [0] * n
    for idx, (u, v) in enumerate(edge_list):
        if (edge_mask >> idx) & 1:
            adj[u] |= 1 << v
            adj[v] |= 1 << u
    best = 0
    for vmask in range(1, 1 << n):
        cnt = vmask.bit_count()
        if cnt <= best:
            continue
        ok = True
        rem = vmask
        while rem:
            lsb = rem & -rem
            v = lsb.bit_length() - 1
            rem ^= lsb
            if (adj[v] & (vmask ^ (1 << v))) != (vmask ^ (1 << v)):
                ok = False
                break
        if ok:
            best = cnt
    return best


def max_deg_mask(n: int, edge_mask: int, edge_list: list[tuple[int, int]]) -> tuple[int, list[int]]:
    deg = [0] * n
    for idx, (u, v) in enumerate(edge_list):
        if (edge_mask >> idx) & 1:
            deg[u] += 1
            deg[v] += 1
    return (max(deg) if deg else 0), deg


class TestErdos778CompleteCliqueStar(unittest.TestCase):
    def test_01_files_hygiene_and_zero_assert(self) -> None:
        files = [
            Path(__file__).resolve(),
            MOD_DIR / "Challenge.lean",
            MOD_DIR / "Solution.lean",
            MOD_DIR / "comparator.json",
            MOD_DIR / "formalization.yaml",
            MOD_DIR / "palomar_report.json",
        ]
        for p in files:
            self.assertTrue(p.exists(), f"Missing file: {p}")
            txt = p.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), txt, f"Forbidden ASCII-36 in {p}")
            if p.suffix == ".py":
                tree = ast.parse(txt)
                asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
                self.assertEqual(len(asserts), 0)

    def test_02_module_headers_and_zero_decide_zero_sorry(self) -> None:
        chal = (MOD_DIR / "Challenge.lean").read_text(encoding="utf-8")
        sol = (MOD_DIR / "Solution.lean").read_text(encoding="utf-8")
        self.assertTrue(chal.startswith("module\n"))
        self.assertTrue(sol.startswith("module\n"))
        sol_clean = strip_lean_comments(sol)
        for tok in ("sorry", "admit", "decide", "native_decide", "axiom"):
            self.assertEqual(len(re.findall(r"\b" + re.escape(tok) + r"\b", sol_clean)), 0, tok)
        for full_name in EXPECTED_THEOREMS:
            short_name = full_name.split("Erdos778.", 1)[1]
            self.assertIn(f"theorem {short_name}", chal)
            self.assertIn(f"public theorem {short_name}", sol_clean)

    def test_03_palomar_comparator_and_yaml_contract(self) -> None:
        comp = json.loads((MOD_DIR / "comparator.json").read_text(encoding="utf-8"))
        self.assertNotIn("external_kernels", comp)
        self.assertTrue(comp.get("enable_nanoda"))
        self.assertEqual(comp.get("challenge_module"), "OeisPalomar.Erdos778CliqueStar.Challenge")
        self.assertEqual(comp.get("solution_module"), "OeisPalomar.Erdos778CliqueStar.Solution")
        self.assertEqual(comp.get("theorem_names"), EXPECTED_THEOREMS)
        self.assertEqual(set(comp.get("permitted_axioms", [])), EXPECTED_AXIOMS)

        doc = yaml.safe_load((MOD_DIR / "formalization.yaml").read_text(encoding="utf-8"))
        self.assertEqual(doc.get("version"), "v0.4")
        self.assertEqual(doc["project"].get("license"), "Apache-2.0")
        self.assertEqual(doc["status"].get("sorry_count"), 0)
        self.assertEqual(doc["status"].get("sorry_in_definitions"), 0)

        rep = json.loads((MOD_DIR / "palomar_report.json").read_text(encoding="utf-8"))
        self.assertEqual(rep.get("status"), "valid")
        self.assertEqual(rep.get("judgement"), "accepted")
        self.assertTrue(rep.get("sandboxed"))
        by_kernel = {item["kernel"]: item["status"] for item in rep.get("kernel_results", [])}
        for kname in ("Lean default", "nanoda", "con-ron"):
            self.assertEqual(by_kernel.get(kname), "success")

    def test_04_orbit_certificates_star6_and_clique6(self) -> None:
        e6 = set(edges_kn(6))
        elist6 = edges_kn(6)
        star6_certs = [
            ((1, 2), (1, 3), [((0, 3), (2, 3)), ((0, 4), (2, 4)), ((0, 5), (2, 5)), ((1, 4), (3, 4)), ((1, 5), (3, 5))]),
            ((0, 3), (0, 4), [((1, 2), (1, 4)), ((1, 3), (1, 5)), ((2, 3), (3, 4)), ((2, 4), (3, 5)), ((2, 5), (4, 5))]),
            ((1, 3), (0, 4), [((0, 3), (3, 5)), ((1, 2), (1, 4)), ((1, 5), (2, 4)), ((2, 3), (3, 4)), ((2, 5), (4, 5))]),
            ((2, 3), (0, 3), [((0, 4), (1, 4)), ((0, 5), (1, 5)), ((1, 2), (1, 3)), ((2, 4), (3, 4)), ((2, 5), (3, 5))]),
            ((3, 4), (0, 5), [((0, 4), (1, 4)), ((1, 2), (1, 5)), ((1, 3), (2, 5)), ((2, 3), (3, 5)), ((2, 4), (4, 5))]),
        ]
        for r2, b2, pairs in star6_certs:
            used = {(0, 1), (0, 2), r2, b2} | {e for p in pairs for e in p}
            self.assertEqual(len(used), 14)
            dummy = next(iter(e6 - used))
            for bits in range(32):
                rmask = sum(1 << elist6.index(e) for e in ((0, 1), r2, dummy))
                bmask = sum(1 << elist6.index(e) for e in ((0, 2), b2))
                for idx, (e0, e1) in enumerate(pairs):
                    if (bits >> idx) & 1:
                        rmask |= 1 << elist6.index(e0)
                        bmask |= 1 << elist6.index(e1)
                    else:
                        rmask |= 1 << elist6.index(e1)
                        bmask |= 1 << elist6.index(e0)
                md_r, _ = max_deg_mask(6, rmask, elist6)
                md_b, deg_b = max_deg_mask(6, bmask, elist6)
                self.assertGreaterEqual(md_b, md_r)
                c = max(range(6), key=lambda v: deg_b[v])
                self.assertTrue(all(deg_b[c] + deg_b[v] >= 5 for v in range(6)))

        clique6_certs = [
            ((0, 2), (0, 3), [((0, 5), (2, 5)), ((1, 2), (1, 4)), ((1, 3), (2, 4)), ((1, 5), (4, 5)), ((3, 4), (3, 5))]),
            ((0, 4), (0, 2), [((0, 5), (3, 5)), ((1, 2), (2, 5)), ((1, 3), (2, 4)), ((1, 4), (3, 4)), ((1, 5), (4, 5))]),
            ((2, 4), (0, 2), [((0, 4), (1, 4)), ((0, 5), (3, 5)), ((1, 2), (4, 5)), ((1, 3), (2, 5)), ((1, 5), (3, 4))]),
            ((4, 5), (0, 2), [((0, 4), (1, 2)), ((0, 5), (3, 5)), ((1, 3), (3, 4)), ((1, 4), (1, 5)), ((2, 4), (2, 5))]),
        ]
        for r2, b2, pairs in clique6_certs:
            used = {(0, 1), (2, 3), r2, b2} | {e for p in pairs for e in p}
            self.assertEqual(len(used), 14)
            dummy = next(iter(e6 - used))
            for bits in range(32):
                rmask = sum(1 << elist6.index(e) for e in ((0, 1), r2, dummy))
                bmask = sum(1 << elist6.index(e) for e in ((2, 3), b2))
                for idx, (e0, e1) in enumerate(pairs):
                    if (bits >> idx) & 1:
                        rmask |= 1 << elist6.index(e0)
                        bmask |= 1 << elist6.index(e1)
                    else:
                        rmask |= 1 << elist6.index(e1)
                        bmask |= 1 << elist6.index(e0)
                self.assertGreaterEqual(clique_num_mask(6, bmask, elist6), 3)
                self.assertLessEqual(clique_num_mask(6, rmask, elist6), 3)


if __name__ == "__main__":
    unittest.main()
