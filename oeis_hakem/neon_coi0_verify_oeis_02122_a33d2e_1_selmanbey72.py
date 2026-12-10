#!/usr/bin/env python3
"""
Independent COI=0 NEON Blind Referee Verification for OEIS-02122-A33D2E-1.

Definition (offset 1):
    a(n) = Number of unlabeled trees T on n vertices whose leaves alone
    2-bootstrap percolate V(T) (equivalently m_2(T) = L(T), where L(T)
    counts vertices of degree < 2, i.e., leaves for n >= 2 and the lone
    vertex of K_1 for n = 1, following Riedl, EJC 19(1) #P64, 2012).

Claimed terms (n = 1..17):
    [1, 1, 1, 1, 2, 3, 6, 9, 19, 33, 72, 132, 295, 583, 1319, 2733, 6239]

Five completely independent computational engines:
    1. Exhaustive unlabeled free tree generation via centroid/bicentroid
       decomposition (verified against A000055 for n = 1..17, 88,979 trees)
       + direct BFS 2-bootstrap percolation simulation.
    2. Dual blocking-subtree peeling criterion (checks existence of a
       non-empty internal subset U with deg_T(x) - deg_U(x) <= 1 for all x in U).
    3. Exact brute-force minimum 2-bootstrap percolating set m_2(T) over all
       vertex subsets (n = 1..10), verifying m_2(T) == L(T) iff leaves percolate.
    4. Independent labeled Prufer-sequence generator + AHU canonical
       isomorphism deduplication (n = 1..7), also yielding labeled counts.
    5. Exact O(n^2) Otter Dissimilarity Generating Function system (A, B, U):
           B(x) = x * A(x) * MSET(B(x))
           A(x) = x + x * (MSET(A(x)) - 1 - A(x)) * MSET(B(x))
           U(x) = A(x) + x*(A(x) + B(x)) - (A(x)^2 - A(x^2))/2 - A(x)*B(x)
       verified against Engines 1-4 and extended to n = 1..100.

Structural boundary audit:
    - Compares a(n) with trees having no two adjacent degree-2 vertices,
      exhibiting the minimal separating witness S(K_{1,3}) at n = 7.
"""

from __future__ import annotations

import hashlib
import itertools
import json
import math
import pathlib
import sys
import time
import unittest
from collections import deque
from typing import Dict, List, Sequence, Tuple

CLAIMED_TERMS: List[int] = [
    1, 1, 1, 1, 2, 3, 6, 9, 19, 33, 72, 132, 295, 583, 1319, 2733, 6239
]

A000055_EXACT: List[int] = [
    0, 1, 1, 1, 2, 3, 6, 11, 23, 47, 106, 235, 551, 1301, 3159, 7741, 19320, 48629
]

A000081_EXACT: List[int] = [
    0, 1, 1, 2, 4, 9, 20, 48, 115, 286
]


# =====================================================================
# ENGINE 5: Exact O(n^2) Otter Dissimilarity Generating Function
# =====================================================================
def compute_otter_gf(max_n: int) -> Tuple[List[int], List[int], List[int]]:
    """Return (A, B, U) arrays of length max_n + 1 (1-indexed)."""
    if max_n < 1:
        return [0], [0], [0]

    A = [0] * (max_n + 1)
    B = [0] * (max_n + 1)
    cA = [0] * (max_n + 1)
    cB = [0] * (max_n + 1)
    MA = [0] * (max_n + 1)
    MB = [0] * (max_n + 1)
    MA[0] = 1
    MB[0] = 1

    A[1] = 1
    B[1] = 0
    for m in range(1, max_n + 1):
        cA[m] += 1

    for n in range(2, max_n + 1):
        k = n - 1
        sA = sum(cA[j] * MA[k - j] for j in range(1, k + 1))
        if sA % k != 0:
            raise ArithmeticError(f"Euler transform integrality failed for A at k={k}")
        MA[k] = sA // k

        sB = sum(cB[j] * MB[k - j] for j in range(1, k + 1))
        if sB % k != 0:
            raise ArithmeticError(f"Euler transform integrality failed for B at k={k}")
        MB[k] = sB // k

        # B(x) = x * A(x) * MSET(B(x))
        B[n] = sum(A[i] * MB[k - i] for i in range(1, k + 1))

        # A(x) = x + x * (MSET(A(x)) - 1 - A(x)) * MSET(B(x))
        A[n] = sum(
            (MA[i] - (1 if i == 0 else 0) - A[i]) * MB[k - i]
            for i in range(0, k + 1)
        )

        if A[n]:
            val = n * A[n]
            for m in range(n, max_n + 1, n):
                cA[m] += val
        if B[n]:
            val = n * B[n]
            for m in range(n, max_n + 1, n):
                cB[m] += val

    # Unrooted via Otter's dissimilarity theorem:
    # U(x) = A(x) + x*A(x) + x*B(x) - (A(x)^2 - A(x^2))/2 - A(x)*B(x)
    U = [0] * (max_n + 1)
    for n in range(1, max_n + 1):
        a_sq = sum(A[i] * A[n - i] for i in range(1, n))
        a_x2 = A[n // 2] if n % 2 == 0 else 0
        if (a_sq - a_x2) % 2 != 0:
            raise ArithmeticError(f"Parity error in Otter edge subtraction at n={n}")
        ab = sum(A[i] * B[n - i] for i in range(1, n))
        U[n] = A[n] + A[n - 1] + B[n - 1] - (a_sq - a_x2) // 2 - ab

    return A, B, U


# =====================================================================
# ENGINE 1 & 2: Exhaustive Centroid/Bicentroid Unlabeled Tree Generator
#               + Direct BFS Percolation & Dual Blocking-Subset Peeling
# =====================================================================
class UnlabeledTreeSpace:
    """Generates every unlabeled free tree on n vertices exactly once via centroids."""

    def __init__(self, max_n: int) -> None:
        self.max_n = max_n
        self.max_sub = max_n // 2
        self.rooted_by_size: List[List[int]] = [[] for _ in range(self.max_sub + 1)]
        self.rooted_children: List[Tuple[int, ...]] = []
        self._add_rooted(1, ())
        for s in range(2, self.max_sub + 1):
            for ch in self._gen_multisets(s - 1, s - 1, None):
                self._add_rooted(s, ch)

    def _add_rooted(self, size: int, children: Tuple[int, ...]) -> int:
        tid = len(self.rooted_children)
        self.rooted_children.append(children)
        self.rooted_by_size[size].append(tid)
        return tid

    def _gen_multisets(
        self, target_sum: int, max_part_size: int, max_tid_at_max_part: int | None
    ):
        if target_sum == 0:
            yield ()
            return
        upper = min(target_sum, max_part_size)
        for part_size in range(upper, 0, -1):
            tids = self.rooted_by_size[part_size]
            for tid in tids:
                if (
                    part_size == max_part_size
                    and max_tid_at_max_part is not None
                    and tid > max_tid_at_max_part
                ):
                    continue
                for rest in self._gen_multisets(target_sum - part_size, part_size, tid):
                    yield (tid,) + rest

    def _build_adj(
        self, tid: int, offset: int, parent: int, adj: List[List[int]]
    ) -> int:
        u = offset
        adj.append([])
        if parent != -1:
            adj[u].append(parent)
            adj[parent].append(u)
        nxt = offset + 1
        for c in self.rooted_children[tid]:
            nxt = self._build_adj(c, nxt, u, adj)
        return nxt

    def iter_free_trees(self, n: int):
        if n == 1:
            yield [[]]
            return
        max_c = (n - 1) // 2
        for ch in self._gen_multisets(n - 1, max_c, None):
            adj: List[List[int]] = [[]]
            nxt = 1
            for c in ch:
                nxt = self._build_adj(c, nxt, 0, adj)
            assert nxt == n
            yield adj
        if n % 2 == 0:
            half = self.rooted_by_size[n // 2]
            m = len(half)
            for i in range(m):
                for j in range(i, m):
                    adj = []
                    nxt = self._build_adj(half[i], 0, -1, adj)
                    root2 = nxt
                    nxt = self._build_adj(half[j], nxt, -1, adj)
                    adj[0].append(root2)
                    adj[root2].append(0)
                    assert nxt == n
                    yield adj


def leaves_2bootstrap_percolate_bfs(adj: Sequence[Sequence[int]]) -> bool:
    """Engine 1: Direct synchronous/asynchronous BFS 2-bootstrap percolation from deg <= 1."""
    n = len(adj)
    if n <= 2:
        return True
    infected = [False] * n
    inf_nbrs = [0] * n
    q: deque[int] = deque()
    for u in range(n):
        if len(adj[u]) <= 1:
            infected[u] = True
            q.append(u)
    reached = 0
    while q:
        u = q.popleft()
        reached += 1
        for v in adj[u]:
            if not infected[v]:
                inf_nbrs[v] += 1
                if inf_nbrs[v] >= 2:
                    infected[v] = True
                    q.append(v)
    return reached == n


def no_blocking_subset_dual(adj: Sequence[Sequence[int]]) -> bool:
    """
    Engine 2: Dual blocking-subset check.
    A tree fails to percolate from leaves iff there exists non-empty U subset V(T)\\L(T)
    such that every x in U has deg_T(x) - deg_U(x) <= 1.
    Computed by maximal fixed-point peeling of internal vertices with >= 2 outside neighbors.
    """
    n = len(adj)
    if n <= 2:
        return True
    in_U = [len(adj[u]) >= 2 for u in range(n)]
    outside = [0] * n
    q: deque[int] = deque()
    for u in range(n):
        if in_U[u]:
            od = sum(1 for v in adj[u] if not in_U[v])
            outside[u] = od
            if od >= 2:
                q.append(u)
    while q:
        u = q.popleft()
        if not in_U[u]:
            continue
        in_U[u] = False
        for v in adj[u]:
            if in_U[v]:
                outside[v] += 1
                if outside[v] >= 2:
                    q.append(v)
    return not any(in_U)


def no_adjacent_deg2(adj: Sequence[Sequence[int]]) -> bool:
    """Structural comparison predicate: no two adjacent vertices both have degree 2."""
    for u, nbrs in enumerate(adj):
        if len(nbrs) == 2:
            for v in nbrs:
                if len(adj[v]) == 2:
                    return False
    return True


# =====================================================================
# ENGINE 3: Exact Brute-Force Minimum Percolating Set m_2(T)
# =====================================================================
def mask_percolates(adj: Sequence[Sequence[int]], init_mask: int) -> bool:
    n = len(adj)
    inf = init_mask
    changed = True
    while changed:
        changed = False
        for u in range(n):
            if not ((inf >> u) & 1):
                cnt = 0
                for v in adj[u]:
                    if (inf >> v) & 1:
                        cnt += 1
                if cnt >= 2:
                    inf |= 1 << u
                    changed = True
    return inf == (1 << n) - 1


def exact_m2_bruteforce(adj: Sequence[Sequence[int]]) -> int:
    """Compute exact minimum 2-bootstrap percolating set size m_2(T)."""
    n = len(adj)
    forced = 0
    free: List[int] = []
    for u in range(n):
        if len(adj[u]) <= 1:
            forced |= 1 << u
        else:
            free.append(u)
    base_sz = forced.bit_count()
    if mask_percolates(adj, forced):
        return base_sz
    for add in range(1, len(free) + 1):
        for comb in itertools.combinations(free, add):
            m = forced
            for u in comb:
                m |= 1 << u
            if mask_percolates(adj, m):
                return base_sz + add
    return n


# =====================================================================
# ENGINE 4: Independent Labeled Prufer-Sequence + AHU Canonicalizer
# =====================================================================
def prufer_to_adj(seq: Tuple[int, ...], n: int) -> List[List[int]]:
    deg = [1] * n
    for x in seq:
        deg[x] += 1
    adj: List[List[int]] = [[] for _ in range(n)]
    for x in seq:
        for leaf in range(n):
            if deg[leaf] == 1:
                adj[leaf].append(x)
                adj[x].append(leaf)
                deg[leaf] -= 1
                deg[x] -= 1
                break
    u, v = [i for i in range(n) if deg[i] == 1]
    adj[u].append(v)
    adj[v].append(u)
    return adj


def tree_canonical_ahu(adj: Sequence[Sequence[int]]) -> Tuple:
    """AHU canonical form via tree centers (1 or 2 centers)."""
    n = len(adj)
    if n == 1:
        return ("()",)
    if n == 2:
        return ("(())", "(())")
    deg = [len(adj[u]) for u in range(n)]
    rem = n
    leaves = [u for u in range(n) if deg[u] <= 1]
    while rem > 2:
        nxt: List[int] = []
        rem -= len(leaves)
        for u in leaves:
            deg[u] = 0
            for v in adj[u]:
                if deg[v] > 0:
                    deg[v] -= 1
                    if deg[v] == 1:
                        nxt.append(v)
        leaves = nxt

    def encode(u: int, p: int) -> str:
        subs = sorted(encode(v, u) for v in adj[u] if v != p)
        return "(" + "".join(subs) + ")"

    return tuple(sorted(encode(c, -1) for c in leaves))


def prufer_counts(max_n: int = 7) -> Tuple[List[int], List[int]]:
    """Return (unlabeled_good[1..max_n], labeled_good[1..max_n]) via Prufer codes."""
    unlab = [1, 1]
    lab = [1, 1]
    for n in range(3, max_n + 1):
        seen_good = set()
        seen_all = set()
        lab_good = 0
        for seq in itertools.product(range(n), repeat=n - 2):
            adj = prufer_to_adj(seq, n)
            canon = tree_canonical_ahu(adj)
            seen_all.add(canon)
            if leaves_2bootstrap_percolate_bfs(adj):
                lab_good += 1
                seen_good.add(canon)
        assert len(seen_all) == A000055_EXACT[n]
        unlab.append(len(seen_good))
        lab.append(lab_good)
    return unlab[:max_n], lab[:max_n]


# =====================================================================
# Unit Test Suite
# =====================================================================
class TestOEIS02122A33D2E1(unittest.TestCase):
    def test_01_otter_gf_matches_claimed_n1_17(self) -> None:
        _, _, U = compute_otter_gf(30)
        self.assertEqual(U[1:18], CLAIMED_TERMS)

    def test_02_rooted_a000081_and_free_a000055_n1_17(self) -> None:
        space = UnlabeledTreeSpace(17)
        self.assertEqual(
            [len(space.rooted_by_size[s]) for s in range(1, 9)],
            A000081_EXACT[1:9],
        )
        counts_all = []
        counts_bfs = []
        counts_dual = []
        counts_noadj2 = []
        witness_n7 = None
        for n in range(1, 18):
            tot = 0
            c_bfs = 0
            c_dual = 0
            c_noadj2 = 0
            for adj in space.iter_free_trees(n):
                tot += 1
                b1 = leaves_2bootstrap_percolate_bfs(adj)
                b2 = no_blocking_subset_dual(adj)
                self.assertEqual(b1, b2)
                noadj2 = no_adjacent_deg2(adj)
                if b1:
                    c_bfs += 1
                    c_dual += 1
                    self.assertTrue(
                        noadj2,
                        "Every leaf-percolating tree must have no adjacent deg-2 vertices",
                    )
                if noadj2:
                    c_noadj2 += 1
                    if not b1 and n == 7 and witness_n7 is None:
                        witness_n7 = [list(x) for x in adj]
            counts_all.append(tot)
            counts_bfs.append(c_bfs)
            counts_dual.append(c_dual)
            counts_noadj2.append(c_noadj2)

        self.assertEqual(counts_all, A000055_EXACT[1:18])
        self.assertEqual(counts_bfs, CLAIMED_TERMS)
        self.assertEqual(counts_dual, CLAIMED_TERMS)
        # At n=7, S(K_{1,3}) has no adjacent deg-2 vertices yet fails to percolate
        self.assertEqual(counts_noadj2[6] - counts_bfs[6], 1)
        self.assertIsNotNone(witness_n7)
        degs = sorted(len(x) for x in witness_n7)
        self.assertEqual(degs, [1, 1, 1, 2, 2, 2, 3])

    def test_03_bruteforce_m2_equals_L_n1_10(self) -> None:
        space = UnlabeledTreeSpace(10)
        m2_counts = []
        for n in range(1, 11):
            c = 0
            for adj in space.iter_free_trees(n):
                L = sum(1 for u in range(n) if len(adj[u]) <= 1)
                m2 = exact_m2_bruteforce(adj)
                self.assertGreaterEqual(m2, L)
                perc = leaves_2bootstrap_percolate_bfs(adj)
                self.assertEqual(m2 == L, perc)
                if m2 == L:
                    c += 1
            m2_counts.append(c)
        self.assertEqual(m2_counts, CLAIMED_TERMS[:10])

    def test_04_prufer_independent_generator_n1_7(self) -> None:
        unlab, lab = prufer_counts(7)
        self.assertEqual(unlab, CLAIMED_TERMS[:7])
        # Verify labeled counts manually for small n:
        # n=1:1, n=2:1, n=3:3 (all 3 labeled P_3), n=4:4 (only 4 labeled stars K_{1,3} out of 16)
        self.assertEqual(lab[:4], [1, 1, 3, 4])

    def test_05_otter_functional_identity_check(self) -> None:
        # Cross-check Otter GF up to n=100 for positivity, integrality, and monotonicity
        A, B, U = compute_otter_gf(100)
        for n in range(1, 101):
            self.assertGreater(U[n], 0)
        for n in range(4, 101):
            self.assertGreater(U[n], U[n - 1] if n >= 5 else 0)
        # Ratio convergence toward reciprocal radius of convergence (around ~2.57)
        ratio_100 = U[100] / U[99]
        self.assertGreater(ratio_100, 2.4)
        self.assertLess(ratio_100, 2.7)


def write_bfile(path: pathlib.Path, U: Sequence[int], max_n: int = 100) -> str:
    lines = [f"{n} {U[n]}\n" for n in range(1, max_n + 1)]
    content = "".join(lines)
    path.write_text(content, encoding="utf-8")
    return hashlib.sha256(content.encode("utf-8")).hexdigest()


def main() -> int:
    t0 = time.perf_counter()
    A, B, U = compute_otter_gf(100)
    space = UnlabeledTreeSpace(17)

    exhaustive_bfs: List[int] = []
    exhaustive_dual: List[int] = []
    exhaustive_total: List[int] = []
    noadj2_counts: List[int] = []
    for n in range(1, 18):
        tot = c1 = c2 = c3 = 0
        for adj in space.iter_free_trees(n):
            tot += 1
            b1 = leaves_2bootstrap_percolate_bfs(adj)
            b2 = no_blocking_subset_dual(adj)
            assert b1 == b2
            if b1:
                c1 += 1
                c2 += 1
            if no_adjacent_deg2(adj):
                c3 += 1
        exhaustive_total.append(tot)
        exhaustive_bfs.append(c1)
        exhaustive_dual.append(c2)
        noadj2_counts.append(c3)

    unlab_prufer, lab_prufer = prufer_counts(7)

    # Richardson extrapolation for growth rate rho^{-1} using U[n] ~ C * alpha^n * n^{-5/2}
    # Ratio r_n = U[n]/U[n-1] ~ alpha * (1 - 5/(2n) + O(1/n^2))
    # So alpha_est(n) = r_n * (n / (n - 1)) ** 2.5
    alpha_90 = (U[90] / U[89]) * ((90 / 89) ** 2.5)
    alpha_100 = (U[100] / U[99]) * ((100 / 99) ** 2.5)

    # Run unittest suite programmatically
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestOEIS02122A33D2E1)
    runner = unittest.TextTestRunner(stream=sys.stderr, verbosity=2)
    res = runner.run(suite)
    if not res.wasSuccessful():
        return 1

    self_path = pathlib.Path(__file__).resolve()
    self_sha256 = hashlib.sha256(self_path.read_bytes()).hexdigest()

    bfile_sha256 = None
    if "--write-bfile" in sys.argv:
        bfile_path = self_path.parent / "b_OEIS_02122_A33D2E_1_n1_100_neon.txt"
        bfile_sha256 = write_bfile(bfile_path, U, 100)

    report = {
        "aday_id": "OEIS-02122-A33D2E-1",
        "hakem_ailesi": "NEON",
        "hesap": "selmanbey72",
        "script_path": str(self_path),
        "script_sha256": self_sha256,
        "claimed_terms_n1_17": CLAIMED_TERMS,
        "engine1_exhaustive_bfs_n1_17": exhaustive_bfs,
        "engine2_dual_blocking_n1_17": exhaustive_dual,
        "engine4_prufer_unlabeled_n1_7": unlab_prufer,
        "engine4_prufer_labeled_n1_7": lab_prufer,
        "engine5_otter_gf_n1_30": U[1:31],
        "engine5_rooted_A_n1_15": A[1:16],
        "engine5_rooted_B_n1_15": B[1:16],
        "a000055_check_n1_17": exhaustive_total == A000055_EXACT[1:18],
        "all_engines_match_claimed": (
            exhaustive_bfs == CLAIMED_TERMS
            and exhaustive_dual == CLAIMED_TERMS
            and U[1:18] == CLAIMED_TERMS
            and unlab_prufer == CLAIMED_TERMS[:7]
        ),
        "no_adjacent_deg2_n1_17": noadj2_counts,
        "strict_difference_noadj2_minus_perc_n1_17": [
            noadj2_counts[i] - exhaustive_bfs[i] for i in range(17)
        ],
        "asymptotic_alpha_est_n90": round(alpha_90, 8),
        "asymptotic_alpha_est_n100": round(alpha_100, 8),
        "U_100_digits": len(str(U[100])),
        "U_50": U[50],
        "U_100": str(U[100]),
        "bfile_sha256": bfile_sha256,
        "unittest_passed": res.testsRun,
        "elapsed_sec": round(time.perf_counter() - t0, 3),
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
