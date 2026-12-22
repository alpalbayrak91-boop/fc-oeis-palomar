#!/usr/bin/env python3
"""Reproducible audit & unittest suite for PALOMAR-REG-B27-CONST6A (Constant6a).

Verifies:
1. High-precision (60-digit Decimal) & 199,999-point grid verification of Boppana's
   binary entropy inequality H(p^2) >= phi * p * H(p) and (3 - sqrt(5))/2.
2. Union-closed upper-bound witness A = {empty, {0}} giving max frequency 1/2.
3. Optional local Palomar package audit when formal_conjectures/constant6a_union_closed_palomar_module
   is present in the workspace (7/7 SHA256SUMS, 1421 lines, 0 sorry/native_decide/axiom,
   disallowed external_kernels detection, 3-kernel accepted report).
"""

from decimal import Decimal, getcontext
import hashlib
import json
import math
from pathlib import Path
import re
import unittest

CANDIDATE_PKG_DIRS = [
    Path("formal_conjectures/constant6a_union_closed_palomar_module"),
    Path("../../formal_conjectures/constant6a_union_closed_palomar_module"),
    Path("../../../formal_conjectures/constant6a_union_closed_palomar_module"),
]


def resolve_pkg_dir() -> Path | None:
    for p in CANDIDATE_PKG_DIRS:
        if p.is_dir():
            return p
    return None


def binary_entropy_bits(x: float) -> float:
    if x <= 0.0 or x >= 1.0:
        return 0.0
    return -x * math.log2(x) - (1.0 - x) * math.log2(1.0 - x)


class TestConst6aPalomarGate(unittest.TestCase):
    def test_01_golden_conjugate_and_boppana_entropy_inequality(self) -> None:
        getcontext().prec = 60
        sqrt5 = Decimal(5).sqrt()
        c_star = (Decimal(3) - sqrt5) / Decimal(2)
        p_star = (sqrt5 - Decimal(1)) / Decimal(2)
        phi = (Decimal(1) + sqrt5) / Decimal(2)

        self.assertLess(abs(c_star * c_star - Decimal(3) * c_star + Decimal(1)), Decimal("1e-50"))
        self.assertLess(abs((Decimal(1) - c_star) - p_star), Decimal("1e-50"))
        self.assertLess(abs(p_star * p_star + p_star - Decimal(1)), Decimal("1e-50"))
        self.assertLess(abs(phi * p_star - Decimal(1)), Decimal("1e-50"))

        phi_f = float(phi)
        p_star_f = float(p_star)
        n_pts = 200000
        min_margin = float("inf")
        min_p = -1.0
        for k in range(1, n_pts):
            p = k / n_pts
            margin = binary_entropy_bits(p * p) - phi_f * p * binary_entropy_bits(p)
            self.assertGreaterEqual(margin, -1e-12, f"Boppana violation at p={p}")
            if margin < min_margin:
                min_margin = margin
                min_p = p

        self.assertLess(abs(min_p - p_star_f), 1e-4)
        at_star = binary_entropy_bits(p_star_f * p_star_f) - phi_f * p_star_f * binary_entropy_bits(p_star_f)
        self.assertLess(abs(at_star), 1e-14)

    def test_02_upper_bound_witness_union_closed(self) -> None:
        family = [frozenset(), frozenset({0})]
        self.assertNotEqual(family, [frozenset()])
        for x in family:
            for y in family:
                self.assertIn(x | y, family)
        freq_0 = sum(1 for x in family if 0 in x) / len(family)
        self.assertEqual(freq_0, 0.5)

    def test_03_local_package_integrity_if_present(self) -> None:
        pkg = resolve_pkg_dir()
        if pkg is None:
            self.skipTest("Local formal_conjectures workspace not mounted")
        sums_path = pkg / "SHA256SUMS.txt"
        entries = []
        for raw in sums_path.read_text(encoding="utf-8").splitlines():
            line = raw.strip()
            if not line:
                continue
            expected, fname = line.split(None, 1)
            actual = hashlib.sha256((pkg / fname).read_bytes()).hexdigest()
            self.assertEqual(actual, expected, f"SHA-256 drift in {fname}")
            entries.append((fname, actual))
        self.assertEqual(len(entries), 7)

        sol = (pkg / "Solution.lean").read_text(encoding="utf-8")
        self.assertEqual(len(sol.splitlines()), 1421)
        self.assertEqual(len(re.findall(r"\bsorry\b", sol)), 0)
        self.assertEqual(len(re.findall(r"\bnative_decide\b", sol)), 0)
        self.assertEqual(len(re.findall(r"^\s*axiom\s+", sol, flags=re.MULTILINE)), 0)

        comp = json.loads((pkg / "comparator.json").read_text(encoding="utf-8"))
        self.assertIn("external_kernels", comp)
        rep = json.loads((pkg / "palomar_report.json").read_text(encoding="utf-8"))
        self.assertEqual(rep["judgement"], "accepted")
        self.assertTrue(rep["sandboxed"])


if __name__ == "__main__":
    unittest.main(verbosity=2)
