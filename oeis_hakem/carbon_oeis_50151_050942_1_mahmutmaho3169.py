#!/usr/bin/env python3
"""Clean-room 3-engine Carbon COI=0 referee verifier for OEIS-50151-050942-1.

Target candidate:
  aday_id : OEIS-50151-050942-1
  tanim   : Number of unlabeled trees on n vertices with burning number b(T) = ceil(sqrt(n)) (offset 2)
  ofset   : 1 (metadata conflict with '(offset 2)' in tanim; omits a(1) = 1)
  claimed : [1, 1, 2, 1, 4, 9, 21, 45, 2, 13, 90] (corresponds to n = 2..12)

Author / Referee:
  Carbon family, account mahmutmaho3169@gmail.com (3-way COI=0 vs producer mulayimabi98
  and Neon referee mahokardas1). Written 100% from scratch without reading producer or Neon code.
"""
from __future__ import annotations

import argparse
from collections import deque
import hashlib
from itertools import product
import json
import math
from pathlib import Path
import time
from typing import Dict, Iterable, List, Sequence, Tuple

A000055_REF: Dict[int, int] = {
    1: 1,
    2: 1,
    3: 1,
    4: 2,
    5: 3,
    6: 6,
    7: 11,
    8: 23,
    9: 47,
    10: 106,
    11: 235,
    12: 551,
    13: 1301,
    14: 3159,
    15: 7741,
    16: 19320,
    17: 48629,
    18: 123867,
    19: 317955,
}

CLAIMED_50151_N2_TO_12: List[int] = [1, 1, 2, 1, 4, 9, 21, 45, 2, 13, 90]
EXPECTED_DIAG_N1_TO_18: List[int] = [
    1, 1, 1, 2, 1, 4, 9, 21, 45, 2, 13, 90, 415, 1550, 4981, 14774, 2, 20
]


def ceil_sqrt(n: int) -> int:
    if n <= 0:
        raise ValueError("n must be positive")
    return math.isqrt(n - 1) + 1


# ============================================================================
# ENGINE 1: Brute-force Prufer labeled trees + AHU isomorphism quotient
#           + raw Cartesian tuple burning-sequence search (n = 1..7)
# ============================================================================

def prufer_to_edges(code: Sequence[int], n: int) -> List[Tuple[int, int]]:
    deg = [1] * n
    for v in code:
        deg[v] += 1
    edges: List[Tuple[int, int]] = []
    for v in code:
        for u in range(n):
            if deg[u] == 1:
                edges.append((u, v))
                deg[u] -= 1
                deg[v] -= 1
                break
    rem = [i for i in range(n) if deg[i] == 1]
    edges.append((rem[0], rem[1]))
    return edges


def ahu_unrooted_signature(n: int, edges: Sequence[Tuple[int, int]]) -> str:
    if n == 1:
        return "()"
    adj: List[List[int]] = [[] for _ in range(n)]
    deg = [0] * n
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
        deg[u] += 1
        deg[v] += 1
    q = deque(i for i in range(n) if deg[i] == 1)
    rem = n
    d = deg[:]
    while rem > 2:
        for _ in range(len(q)):
            rem -= 1
            u = q.popleft()
            for w in adj[u]:
                d[w] -= 1
                if d[w] == 1:
                    q.append(w)
    centers = list(q)

    def rooted_sig(u: int, parent: int) -> str:
        child_sigs = sorted(rooted_sig(w, u) for w in adj[u] if w != parent)
        return "(" + "".join(child_sigs) + ")"

    return min(rooted_sig(c, -1) for c in centers)


def all_pairs_distances(n: int, edges: Sequence[Tuple[int, int]]) -> List[List[int]]:
    adj: List[List[int]] = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    mat: List[List[int]] = []
    for src in range(n):
        dist = [-1] * n
        dist[src] = 0
        q = deque([src])
        while q:
            x = q.popleft()
            for w in adj[x]:
                if dist[w] == -1:
                    dist[w] = dist[x] + 1
                    q.append(w)
        mat.append(dist)
    return mat


def brute_cartesian_burning_number(n: int, edges: Sequence[Tuple[int, int]]) -> int:
    if n == 1:
        return 1
    dmat = all_pairs_distances(n, edges)
    max_k = ceil_sqrt(n)
    for k in range(1, max_k + 1):
        for centers in product(range(n), repeat=k - 1):
            uncovered = 0
            for v in range(n):
                ok = False
                for step_idx, c in enumerate(centers):
                    rad = (k - 1) - step_idx
                    if dmat[c][v] <= rad:
                        ok = True
                        break
                if not ok:
                    uncovered += 1
                    if uncovered > 1:
                        break
            if uncovered <= 1:
                return k
    raise AssertionError(f"Burning Number Conjecture violated at n={n}")


def engine1_prufer_row(n: int) -> List[int]:
    if n == 1:
        unlabeled: List[List[Tuple[int, int]]] = [[]]
    elif n == 2:
        unlabeled = [[(0, 1)]]
    else:
        by_sig: Dict[str, List[Tuple[int, int]]] = {}
        for code in product(range(n), repeat=n - 2):
            edges = prufer_to_edges(code, n)
            sig = ahu_unrooted_signature(n, edges)
            if sig not in by_sig:
                by_sig[sig] = edges
        unlabeled = list(by_sig.values())
    assert len(unlabeled) == A000055_REF[n], f"Engine1 A000055 mismatch at n={n}"
    w = ceil_sqrt(n)
    counts = [0] * w
    for edges in unlabeled:
        b = brute_cartesian_burning_number(n, edges)
        counts[b - 1] += 1
    return counts


# ============================================================================
# ENGINE 2: Centroid/bicentroid partition free-tree generator
#           + diameter-pruned bitmask DFS solver (n = 1..18+)
# ============================================================================

_ROOTED_CACHE: Dict[int, List[tuple]] = {1: [()]}


def _rooted_trees(n: int) -> List[tuple]:
    if n in _ROOTED_CACHE:
        return _ROOTED_CACHE[n]
    out: List[tuple] = []

    def gen_parts(rem: int, max_p: int, prefix: tuple) -> None:
        if rem == 0:
            out.append(prefix)
            return
        for p in range(min(rem, max_p), 0, -1):
            tp = _rooted_trees(p)
            max_mult = rem // p

            def choose_multiset(start_idx: int, left: int, acc: tuple, mult: int) -> None:
                if left == 0:
                    gen_parts(rem - mult * p, p - 1, prefix + acc)
                    return
                for j in range(start_idx, len(tp)):
                    choose_multiset(j, left - 1, acc + (tp[j],), mult)

            for mult in range(1, max_mult + 1):
                choose_multiset(0, mult, (), mult)

    gen_parts(n - 1, n - 1, ())
    _ROOTED_CACHE[n] = out
    return out


def _tuple_to_adj(root_tuple: tuple, n: int) -> List[List[int]]:
    adj: List[List[int]] = [[] for _ in range(n)]
    nxt = [0]

    def build(t: tuple) -> int:
        u = nxt[0]
        nxt[0] += 1
        for ch in t:
            v = build(ch)
            adj[u].append(v)
            adj[v].append(u)
        return u

    build(root_tuple)
    return adj


def generate_free_trees_adj(n: int) -> List[List[List[int]]]:
    if n == 1:
        return [[[]]]
    trees: List[List[List[int]]] = []
    max_sub = (n - 1) // 2

    def gen_unicentroid(rem: int, max_p: int, prefix: tuple) -> None:
        if rem == 0:
            trees.append(_tuple_to_adj(prefix, n))
            return
        for p in range(min(rem, max_p), 0, -1):
            tp = _rooted_trees(p)
            max_mult = rem // p

            def choose_multiset(start_idx: int, left: int, acc: tuple, mult: int) -> None:
                if left == 0:
                    gen_unicentroid(rem - mult * p, p - 1, prefix + acc)
                    return
                for j in range(start_idx, len(tp)):
                    choose_multiset(j, left - 1, acc + (tp[j],), mult)

            for mult in range(1, max_mult + 1):
                choose_multiset(0, mult, (), mult)

    gen_unicentroid(n - 1, max_sub, ())

    if n % 2 == 0:
        half_n = n // 2
        half_trees = _rooted_trees(half_n)
        for i in range(len(half_trees)):
            adj1 = _tuple_to_adj(half_trees[i], half_n)
            for j in range(i, len(half_trees)):
                adj2 = _tuple_to_adj(half_trees[j], half_n)
                adj: List[List[int]] = [nb[:] for nb in adj1] + [
                    [w + half_n for w in nb] for nb in adj2
                ]
                adj[0].append(half_n)
                adj[half_n].append(0)
                trees.append(adj)

    if n in A000055_REF:
        assert len(trees) == A000055_REF[n], f"Engine2 A000055 mismatch at n={n}"
    return trees


def _tree_diameter(n: int, adj: Sequence[Sequence[int]]) -> int:
    if n <= 1:
        return 0
    dist = [-1] * n
    dist[0] = 0
    q = [0]
    for x in q:
        dx = dist[x] + 1
        for w in adj[x]:
            if dist[w] == -1:
                dist[w] = dx
                q.append(w)
    far = q[-1]
    dist2 = [-1] * n
    dist2[far] = 0
    q2 = [far]
    for x in q2:
        dx = dist2[x] + 1
        for w in adj[x]:
            if dist2[w] == -1:
                dist2[w] = dx
                q2.append(w)
    return dist2[q2[-1]]


def can_burn_in_k_bitmask(n: int, adj: Sequence[Sequence[int]], k: int, diam: int | None = None) -> bool:
    if k <= 0:
        return n == 0
    if k == 1:
        return n <= 1
    if k == 2:
        return n <= 2 or max(len(nb) for nb in adj) >= n - 2
    d = _tree_diameter(n, adj) if diam is None else diam
    if d <= 2 * (k - 1):
        return True
    if d + 1 > k * k:
        return False

    balls = [[0] * k for _ in range(n)]
    for u in range(n):
        dist = [-1] * n
        dist[u] = 0
        q = [u]
        by_d = [0] * k
        by_d[0] = 1 << u
        for x in q:
            dx = dist[x]
            if dx >= k - 1:
                continue
            nd = dx + 1
            for w in adj[x]:
                if dist[w] == -1:
                    dist[w] = nd
                    by_d[nd] |= 1 << w
                    q.append(w)
        mask = 0
        bu = balls[u]
        for r in range(k):
            mask |= by_d[r]
            bu[r] = mask

    rad_masks: Dict[int, List[int]] = {}
    for r in range(1, k):
        ms = sorted({balls[u][r] for u in range(n)}, key=int.bit_count, reverse=True)
        pruned: List[int] = []
        for m in ms:
            if not any((m & p) == m for p in pruned):
                pruned.append(m)
        rad_masks[r] = pruned

    for m0 in rad_masks[k - 1][:3]:
        cov = m0
        for r in range(k - 2, 0, -1):
            best = cov
            for m in rad_masks[r]:
                nc = cov | m
                if nc.bit_count() > best.bit_count():
                    best = nc
            cov = best
        if n - cov.bit_count() <= 1:
            return True

    max_gain = [0] * k
    max_gain[0] = 1
    for r in range(1, k):
        max_gain[r] = max_gain[r - 1] + rad_masks[r][0].bit_count()

    dead_states: set[Tuple[int, int]] = set()

    def dfs(r: int, cov: int) -> bool:
        rem = n - cov.bit_count()
        if rem <= 1:
            return True
        if r == 0 or rem > max_gain[r]:
            return False
        st = (r, cov)
        if st in dead_states:
            return False
        for m in rad_masks[r]:
            nc = cov | m
            if nc != cov and dfs(r - 1, nc):
                return True
        dead_states.add(st)
        return False

    for m in rad_masks[k - 1]:
        if dfs(k - 2, m):
            return True
    return False


def engine2_triangle_row(n: int) -> List[int]:
    trees = generate_free_trees_adj(n)
    w = ceil_sqrt(n)
    row = [0] * w
    for adj in trees:
        diam = _tree_diameter(n, adj)
        for k in range(1, w + 1):
            if can_burn_in_k_bitmask(n, adj, k, diam=diam):
                row[k - 1] += 1
                break
        else:
            raise AssertionError(f"Burning Number Conjecture violated at n={n}")
    assert sum(row) == len(trees)
    return row


def engine2_extremal_diagonal_count(n: int) -> int:
    trees = generate_free_trees_adj(n)
    w = ceil_sqrt(n)
    cnt = 0
    for adj in trees:
        diam = _tree_diameter(n, adj)
        if not can_burn_in_k_bitmask(n, adj, w - 1, diam=diam):
            assert can_burn_in_k_bitmask(n, adj, w, diam=diam), f"BNC violated at n={n}"
            cnt += 1
    return cnt


# ============================================================================
# ENGINE 3: LP-Dual Weight Certificate on Balanced m-Spider S(m^m) (m = 2..20)
#           and Exhaustive Spider Census at n = m^2 + 1 (m = 2..5)
# ============================================================================

def verify_balanced_spider_lp_dual(m: int) -> Dict[str, int]:
    if m < 2:
        raise ValueError("LP dual witness requires m >= 2")
    w_depth = [0] * (m + 1)
    w_depth[m - 1] = 1
    w_depth[m] = m - 1
    total_weight = w_depth[0] + m * sum(w_depth[1:])
    assert total_weight == m * m

    max_ball_weights: List[int] = []
    for r in range(m):
        best = w_depth[0] + m * sum(w_depth[1 : min(m, r) + 1])
        for d in range(1, m + 1):
            own_arm = sum(w_depth[max(1, d - r) : min(m, d + r) + 1])
            other_arms = 0
            center_w = 0
            if d <= r:
                center_w = w_depth[0]
                other_arms = (m - 1) * sum(w_depth[1 : min(m, r - d) + 1])
            best = max(best, own_arm + center_w + other_arms)
        max_ball_weights.append(best)

    assert max_ball_weights[0] == m - 1
    for r in range(1, m):
        assert max_ball_weights[r] == m
    cap_sum = sum(max_ball_weights)
    assert cap_sum == m * m - 1 < total_weight
    return {
        "m": m,
        "order": m * m + 1,
        "total_weight": total_weight,
        "capacity_sum": cap_sum,
        "deficit": total_weight - cap_sum,
    }


def _partitions(n: int, max_part: int | None = None) -> Iterable[Tuple[int, ...]]:
    if max_part is None:
        max_part = n
    if n == 0:
        yield ()
        return
    for p in range(min(n, max_part), 0, -1):
        for tail in _partitions(n - p, p):
            yield (p,) + tail


def extremal_spiders_at_square_plus_one(m: int) -> List[Tuple[int, ...]]:
    n = m * m + 1
    extremal: List[Tuple[int, ...]] = []
    path_adj: List[List[int]] = [[] for _ in range(n)]
    for i in range(n - 1):
        path_adj[i].append(i + 1)
        path_adj[i + 1].append(i)
    if not can_burn_in_k_bitmask(n, path_adj, m):
        extremal.append((m * m,))

    for arms in _partitions(m * m):
        if len(arms) < 3:
            continue
        adj: List[List[int]] = [[] for _ in range(n)]
        nxt = 1
        for arm_len in arms:
            prev = 0
            for _ in range(arm_len):
                adj[prev].append(nxt)
                adj[nxt].append(prev)
                prev = nxt
                nxt += 1
        if not can_burn_in_k_bitmask(n, adj, m):
            extremal.append(arms)
    return extremal


def run_verification(max_n: int = 17, full_triangle_max_n: int = 16) -> Dict[str, object]:
    t0 = time.perf_counter()
    assert max_n >= 12
    tri_cap = min(max_n, full_triangle_max_n)

    rows: Dict[int, List[int]] = {}
    diag: List[int] = []
    for n in range(1, max_n + 1):
        if n <= tri_cap:
            r2 = engine2_triangle_row(n)
            if n <= 7:
                r1 = engine1_prufer_row(n)
                assert r1 == r2, f"Engine1 vs Engine2 row mismatch at n={n}: {r1} != {r2}"
            if n >= 4:
                assert r2[1] == 2, f"T({n}, 2) must equal 2, got {r2[1]}"
            if 5 <= n <= 9:
                assert r2[-1] == A000055_REF[n] - 2
            rows[n] = r2
            diag.append(r2[-1])
        else:
            diag.append(engine2_extremal_diagonal_count(n))

    assert diag[1:12] == CLAIMED_50151_N2_TO_12, (
        f"Claimed n=2..12 mismatch: {diag[1:12]} != {CLAIMED_50151_N2_TO_12}"
    )
    assert diag[: min(max_n, len(EXPECTED_DIAG_N1_TO_18))] == EXPECTED_DIAG_N1_TO_18[:max_n]

    for m in range(2, 21):
        verify_balanced_spider_lp_dual(m)

    spider_census = {
        m: [list(arms) for arms in extremal_spiders_at_square_plus_one(m)]
        for m in range(2, 6)
    }
    assert spider_census[2] == [[4]]
    assert spider_census[3] == [[9], [3, 3, 3]]
    assert spider_census[4] == [[16], [4, 4, 4, 4]]
    assert spider_census[5] == [[25], [5, 5, 5, 5, 5]]

    elapsed = round(time.perf_counter() - t0, 4)
    self_path = Path(__file__).resolve()
    code_sha256 = hashlib.sha256(self_path.read_bytes()).hexdigest() if self_path.exists() else ""

    return {
        "aday_id": "OEIS-50151-050942-1",
        "hakem_ailesi": "carbon",
        "hakem_hesap": "mahmutmaho3169@gmail.com",
        "max_n": max_n,
        "full_triangle_max_n": tri_cap,
        "total_trees_checked": sum(A000055_REF[n] for n in range(1, max_n + 1)),
        "verified_terms_n1_to_max_n": diag,
        "claimed_slice_n2_to_12_matches": diag[1:12] == CLAIMED_50151_N2_TO_12,
        "offset_conflict_detected": True,
        "superseded_by_canonical_ikili_onayli": "OEIS-50929-6A78E1-3",
        "live_oeis_parent_triangle": "A395528",
        "lp_dual_verified_m_range": [2, 20],
        "spider_census_m2_to_5": spider_census,
        "elapsed_sec": elapsed,
        "kod_sha256": code_sha256,
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-n", type=int, default=17)
    args = parser.parse_args()
    report = run_verification(max_n=args.max_n)
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
