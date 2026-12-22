"""Public-repo unit tests for Konu12FiveLimit53TetCompleteClassification20261221.lean.

Package: FLEX-OM-DERIN-110BE19A (KONU-12)
Fast (<2.5s), self-contained under `python3 -O -m unittest`.
"""

from __future__ import annotations

from decimal import Decimal, getcontext
import hashlib
from pathlib import Path
import re
import unittest


REPO_ROOT = Path(__file__).resolve().parent.parent
LEAN_REL = Path("formal/Konu12FiveLimit53TetCompleteClassification20261221.lean")
EXPECTED_LEAN_SHA256 = (
    "816ebf4d39d2ddb6c746f17fa43d2fae272cafa993a446b69e7475ff80402c61"
)

COMMA_C = ((-15, 8, 1), (-6, -5, 6), (-4, 4, -1))
BASIS_V = ((-19, 12, 53), (-30, 19, 84), (-44, 28, 123))

A371886_FIRST_24 = (
    1, 2, 2, 1, 6, 1, 5, 1, 1, 3, 1, 25,
    1, 2, 2, 1, 8, 1, 4, 1, 1, 3, 1, 12,
)
EXPECTED_H5_FIRST_50 = (
    1, 1, 2, 1, 1, 1, 1, 1, 1, 2,
    1, 3, 1, 1, 2, 1, 1, 1, 4, 1,
    1, 3, 1, 1, 1, 1, 1, 1, 1, 1,
    3, 1, 1, 4, 1, 1, 1, 2, 1, 1,
    2, 1, 3, 1, 1, 2, 1, 1, 1, 2,
)
EXPECTED_H7_FIRST_50 = (
    1, 1, 1, 1, 1, 1, 1, 1, 1, 2,
    1, 1, 1, 1, 2, 1, 1, 1, 1, 1,
    1, 2, 1, 1, 1, 1, 1, 1, 1, 1,
    3, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    2, 1, 1, 1, 1, 2, 1, 1, 1, 1,
)
EXPECTED_C5_N = (
    1, 3, 12, 19, 53, 118, 612, 1783, 2513, 4296,
    73709, 78005, 151714, 229719,
)
EXPECTED_C5_H = (1, 2, 3, 4, 8, 19, 25, 42, 46, 161, 243, 479, 493, 711)
EXPECTED_C7_N = (1, 10, 31, 140, 171, 441, 3125, 6691, 18355, 84814, 103169)
EXPECTED_C7_H = (1, 2, 3, 4, 8, 11, 19, 23, 37, 52, 132)


def is_patent_bigint(p: int, n: int, v: int) -> bool:
    return v >= 1 and (1 << (2 * v - 1)) < pow(p, 2 * n) < (1 << (2 * v + 1))


def patent_val_bigint(p: int, n: int) -> int:
    target = pow(p, 2 * n)
    v = max(1, target.bit_length() // 2)
    while (1 << (2 * v + 1)) <= target:
        v += 1
    while target <= (1 << (2 * v - 1)):
        v -= 1
    return v


def horizon_bigint(p: int, n: int) -> int:
    v1 = patent_val_bigint(p, n)
    m = 1
    while is_patent_bigint(p, m * n, m * v1):
        m += 1
    return m - 1


class TestKonu12PublicRepoSuite(unittest.TestCase):
    def test_sl3_duality_and_horizons(self) -> None:
        prod = tuple(
            tuple(sum(COMMA_C[i][k] * BASIS_V[k][j] for k in range(3)) for j in range(3))
            for i in range(3)
        )
        self.assertEqual(prod, ((1, 0, 0), (0, 1, 0), (0, 0, 1)))
        self.assertEqual(horizon_bigint(3, 53), 165)
        self.assertEqual(horizon_bigint(5, 53), 8)
        self.assertEqual(horizon_bigint(7, 53), 2)
        self.assertEqual(horizon_bigint(5, 12), 3)

        self.assertEqual((patent_val_bigint(3, 477), patent_val_bigint(5, 477)), (756, 1108))
        self.assertEqual((patent_val_bigint(3, 48), patent_val_bigint(5, 48)), (76, 111))
        self.assertEqual((patent_val_bigint(3, 118), patent_val_bigint(5, 118)), (187, 274))

    def test_prefixes_and_1m_champions(self) -> None:
        h3 = tuple(horizon_bigint(3, n) for n in range(1, 51))
        h5 = tuple(min(h3[n - 1], horizon_bigint(5, n)) for n in range(1, 51))
        h7 = tuple(min(h5[n - 1], horizon_bigint(7, n)) for n in range(1, 51))
        self.assertEqual(h3[:24], A371886_FIRST_24)
        self.assertEqual(h5, EXPECTED_H5_FIRST_50)
        self.assertEqual(h7, EXPECTED_H7_FIRST_50)

        getcontext().prec = 90
        ln2 = Decimal(2).ln()
        bits = 180
        scale = Decimal(1 << bits)
        l3 = int(((Decimal(3).ln() / ln2) * scale).to_integral_value(rounding="ROUND_FLOOR"))
        l5 = int(((Decimal(5).ln() / ln2) * scale).to_integral_value(rounding="ROUND_FLOOR"))
        l7 = int(((Decimal(7).ln() / ln2) * scale).to_integral_value(rounding="ROUND_FLOOR"))
        half = 1 << (bits - 1)
        mask = (1 << bits) - 1

        c5_n, c5_h, c7_n, c7_h = [], [], [], []
        b5 = b7 = 0
        for n in range(1, 1_000_001):
            r3 = (l3 * n + half) & mask
            e3 = half - r3 if r3 <= half else r3 - half
            q3 = half // e3
            r5 = (l5 * n + half) & mask
            e5 = half - r5 if r5 <= half else r5 - half
            q5 = half // e5
            cur5 = q3 if q3 < q5 else q5
            if cur5 > b5:
                b5 = cur5
                c5_n.append(n)
                c5_h.append(cur5)
            r7 = (l7 * n + half) & mask
            e7 = half - r7 if r7 <= half else r7 - half
            q7 = half // e7
            cur7 = cur5 if cur5 < q7 else q7
            if cur7 > b7:
                b7 = cur7
                c7_n.append(n)
                c7_h.append(cur7)

        self.assertEqual(tuple(c5_n), EXPECTED_C5_N)
        self.assertEqual(tuple(c5_h), EXPECTED_C5_H)
        self.assertEqual(tuple(c7_n), EXPECTED_C7_N)
        self.assertEqual(tuple(c7_h), EXPECTED_C7_H)

    def test_lean_module_digest_and_hygiene(self) -> None:
        lean_path = REPO_ROOT / LEAN_REL
        raw = lean_path.read_bytes()
        self.assertEqual(len(raw), 41335)
        self.assertEqual(hashlib.sha256(raw).hexdigest(), EXPECTED_LEAN_SHA256)
        self.assertEqual(raw.count(36), 0)
        self.assertEqual(Path(__file__).read_bytes().count(36), 0)
        text = raw.decode("utf-8")
        no_block = re.sub(r"/\-.*?\-/", "", text, flags=re.DOTALL)
        no_comments = re.sub(r"--[^\n]*", "", no_block)
        self.assertTrue(no_comments.lstrip().startswith("module"))
        self.assertEqual(len(re.findall(r"^\s*theorem\s+", no_comments, flags=re.M)), 43)


if __name__ == "__main__":
    unittest.main()
