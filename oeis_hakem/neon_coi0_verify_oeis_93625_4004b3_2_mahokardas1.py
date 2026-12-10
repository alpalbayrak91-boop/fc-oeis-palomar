#!/usr/bin/env python3
r"""Independent COI=0 Neon blind verifier for OEIS-93625-4004B3-2.

Definition:
    a(e) = maximum size of a subset S subseteq Z/(2^e Z) such that no two
    distinct elements u, v in S satisfy (u - v) mod 2^e in {x^4 mod 2^e} \ {0},
    for e >= 1 (offset 1).

Author: mahokardas1 (COI=0 Neon blind referee; written from scratch without
reading producer or prior referee code).

Verification engines:
    1. Exhaustive 2^n brute-force MIS on raw Cayley graph G_{4,e} (e=1..4).
    2. Exact bitmask branch-and-bound with clique-cover upper bound (e=1..6).
    3. Exact 2-adic lexicographic product isomorphism check
       G_{4,e} ~= C_16[G_{4,e-4}] for e=5..14 (n up to 16384), plus explicit
       independent-set witness construction and edge-free verification (e=1..12).
    4. Closed-form a(e) = 2^(e - 1 - (e - 1)//4) and recurrence a(e+4) = 8*a(e)
       plus universal k>=3 theorem check (k=3,4,5,6) and k=2 exception check.
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import sys
import unittest
from typing import List, Sequence, Set, Tuple

CLAIMED_TERMS: Tuple[int, ...] = (1, 2, 4, 8, 8, 16, 32, 64, 64, 128, 256, 512)


def nonzero_kth_powers_mod_2e(k: int, e: int) -> Set[int]:
    n = 1 << e
    return {pow(x, k, n) for x in range(n)} - {0}


def build_cayley_adj_bitmasks(k: int, e: int) -> Tuple[int, List[int], Set[int]]:
    n = 1 << e
    kp = nonzero_kth_powers_mod_2e(k, e)
    diffs = {d for x in kp for d in (x, (-x) % n)}
    adj = [0] * n
    for u in range(n):
        mask = 0
        for d in diffs:
            v = (u + d) % n
            if v != u:
                mask |= 1 << v
        adj[u] = mask
    return n, adj, diffs


def engine1_bruteforce_mis(n: int, adj: Sequence[int]) -> int:
    """Zero-pruning exhaustive enumeration over all 2^n subsets."""
    best = 0
    for subset in range(1 << n):
        sz = subset.bit_count()
        if sz <= best:
            continue
        valid = True
        rem = subset
        while rem:
            lsb = rem & -rem
            v = lsb.bit_length() - 1
            if adj[v] & subset:
                valid = False
                break
            rem &= ~lsb
        if valid:
            best = sz
    return best


def engine2_bnb_clique_cover_mis(n: int, adj: Sequence[int]) -> int:
    """Exact bitmask branch-and-bound with greedy clique-cover upper bound."""
    best = [0]

    def clique_cover_upper_bound(cands: int) -> int:
        rem = cands
        cliques = 0
        while rem:
            cliques += 1
            clique = 0
            avail = rem
            while avail:
                lsb = avail & -avail
                v = lsb.bit_length() - 1
                clique |= lsb
                avail &= adj[v]
            rem &= ~clique
        return cliques

    def search(cands: int, cur_size: int) -> None:
        if cands == 0:
            if cur_size > best[0]:
                best[0] = cur_size
            return
        if cur_size + cands.bit_count() <= best[0]:
            return
        if cur_size + clique_cover_upper_bound(cands) <= best[0]:
            return
        rem = cands
        pivot = -1
        pivot_deg = -1
        while rem:
            lsb = rem & -rem
            v = lsb.bit_length() - 1
            deg = (adj[v] & cands).bit_count()
            if deg > pivot_deg:
                pivot_deg = deg
                pivot = v
            rem &= ~lsb
        bit = 1 << pivot
        search(cands & ~bit & ~adj[pivot], cur_size + 1)
        search(cands & ~bit, cur_size)

    search((1 << n) - 1, 0)
    return best[0]


def verify_2adic_lexicographic_decomposition(e: int) -> bool:
    """Verify S_e = {m in Z/2^e Z : m == 1 (mod 16)} U {16*y : y in S_{e-4}}."""
    if e < 5:
        raise ValueError("Decomposition applies for e >= 5")
    n = 1 << e
    s_e = nonzero_kth_powers_mod_2e(4, e)
    s_prev = nonzero_kth_powers_mod_2e(4, e - 4)
    odd_part = {m for m in range(1, n, 16)}
    even_part = {16 * y for y in s_prev}
    return s_e == (odd_part | even_part)


def construct_optimal_witness(e: int) -> List[int]:
    """Recursively construct an explicit optimal independent set in G_{4,e}."""
    if e <= 4:
        n = 1 << e
        return list(range(0, n, 2))
    sub = construct_optimal_witness(e - 4)
    witness: List[int] = []
    for r in range(0, 16, 2):
        for y in sub:
            witness.append(r + 16 * y)
    return sorted(witness)


def verify_witness_independent(e: int, witness: Sequence[int]) -> bool:
    """Check directly that no two witness elements differ by a nonzero 4th power mod 2^e."""
    n = 1 << e
    s_e = nonzero_kth_powers_mod_2e(4, e)
    diffs = {d for x in s_e for d in (x, (-x) % n)}
    if len(set(witness)) != len(witness):
        return False
    wset = set(witness)
    for u in witness:
        if u < 0 or u >= n:
            return False
        for d in diffs:
            if (u + d) % n in wset:
                return False
    return True


def a4_closed_form(e: int) -> int:
    if e < 1:
        raise ValueError("e must be >= 1")
    return 1 << (e - 1 - (e - 1) // 4)


def ak_closed_form(k: int, e: int) -> int:
    if k < 3 or e < 1:
        raise ValueError("Requires k >= 3 and e >= 1")
    return 1 << (e - 1 - (e - 1) // k)


def verify_universal_k_decomposition(k: int, e: int) -> bool:
    """For k = 2^r * u >= 3 and e >= k + 1, verify 2-adic coset decomposition."""
    n = 1 << e
    s_e = nonzero_kth_powers_mod_2e(k, e)
    s_prev = nonzero_kth_powers_mod_2e(k, e - k)
    r = (k & -k).bit_length() - 1
    if r == 0:
        odd_part = {m for m in range(1, n, 2)}
    else:
        step = 1 << (r + 2)
        odd_part = {m for m in range(1, n, step)}
    even_part = {(1 << k) * y for y in s_prev}
    return s_e == (odd_part | even_part)


def generate_bfile_text(max_e: int = 100) -> str:
    return "\n".join(f"{e} {a4_closed_form(e)}" for e in range(1, max_e + 1)) + "\n"


class TestOEIS936254004B32(unittest.TestCase):
    def test_01_engine1_bruteforce_e1_to_e4(self) -> None:
        got = [engine1_bruteforce_mis(*build_cayley_adj_bitmasks(4, e)[:2]) for e in range(1, 5)]
        self.assertEqual(got, list(CLAIMED_TERMS[:4]))

    def test_02_engine2_bnb_e1_to_e6(self) -> None:
        got = [engine2_bnb_clique_cover_mis(*build_cayley_adj_bitmasks(4, e)[:2]) for e in range(1, 7)]
        self.assertEqual(got, list(CLAIMED_TERMS[:6]))

    def test_03_2adic_lexicographic_isomorphism_e5_to_e14(self) -> None:
        for e in range(5, 15):
            self.assertTrue(verify_2adic_lexicographic_decomposition(e), f"Failed at e={e}")

    def test_04_explicit_witness_e1_to_e12(self) -> None:
        for e in range(1, 13):
            w = construct_optimal_witness(e)
            self.assertEqual(len(w), CLAIMED_TERMS[e - 1])
            self.assertTrue(verify_witness_independent(e, w), f"Witness invalid at e={e}")

    def test_05_closed_form_and_recurrence_e1_to_e100(self) -> None:
        terms12 = tuple(a4_closed_form(e) for e in range(1, 13))
        self.assertEqual(terms12, CLAIMED_TERMS)
        for e in range(1, 97):
            self.assertEqual(a4_closed_form(e + 4), 8 * a4_closed_form(e))

    def test_06_universal_k_ge_3_and_k2_exception(self) -> None:
        n2, adj2, _ = build_cayley_adj_bitmasks(2, 3)
        self.assertEqual(engine1_bruteforce_mis(n2, adj2), 3)
        for k in (3, 4, 5, 6):
            for e in range(1, 7):
                n, adj, _ = build_cayley_adj_bitmasks(k, e)
                self.assertEqual(engine2_bnb_clique_cover_mis(n, adj), ak_closed_form(k, e))
            for e in range(k + 1, k + 6):
                self.assertTrue(verify_universal_k_decomposition(k, e), f"k={k}, e={e}")


def main() -> int:
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestOEIS936254004B32)
    runner = unittest.TextTestRunner(verbosity=2)
    result = runner.run(suite)
    if not result.wasSuccessful():
        return 1
    terms = [a4_closed_form(e) for e in range(1, 13)]
    src_path = pathlib.Path(__file__)
    sha256 = hashlib.sha256(src_path.read_bytes()).hexdigest() if src_path.exists() else "stdin"
    payload = {
        "aday_id": "OEIS-93625-4004B3-2",
        "hakem": "mahokardas1",
        "terms_e1_12": terms,
        "matches_claimed": tuple(terms) == CLAIMED_TERMS,
        "kod_sha256": sha256,
        "tests_run": result.testsRun,
    }
    print("SUMMARY_JSON:", json.dumps(payload, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
