#!/usr/bin/env python3
"""Clean-room Carbon (COI=0) blind referee & KONU-4 exact generating-function solver
for OEIS-02122-A33D2E-1:
  a(n) = Number of unlabeled trees T on n >= 1 vertices whose leaves alone
         2-bootstrap percolate V(T) (equivalently m_2(T) = L(T), offset 1).

Account : mahmutmaho3169@gmail.com (Carbon family, COI=0 vs producer & Neon referee)
Package : OEIS-02122-A33D2E-1-CARBON-COI0-20261212

Three independent clean-room verification engines:
1. Engine 1 (Centroid Decomposition + Direct BFS + Obstruction Check):
   Enumerates all non-isomorphic unlabeled rooted trees (A000081) and free trees (A000055)
   from scratch via centroid decomposition without external libraries, runs synchronous
   2-neighbor bootstrap percolation from L(T) = {v : deg(v) <= 1}, and verifies the
   if-and-only-if obstruction criterion (no nonempty S subset V\\L with |N(u)\\S| <= 1)
   and the series-reduced tree theorem (every tree with no degree-2 vertex percolates).
2. Engine 2 (Exact Coupled Euler-Transform & Otter Dissimilarity OGF System, O(N^2)):
   Classifies absorbable limbs (rooted subtrees attached to an external parent edge) into
   disjoint classes A (self-percolating + absorbable) and B (parent-triggered absorbable):
     B(x) = x * A(x) * EulerTransform(B)(x)
     A(x) = x + x * (EulerTransform(A)(x) - 1 - A(x)) * EulerTransform(B)(x)
     T_rooted(x) = A(x) + x * (A(x) + B(x))
     T(x) = A(x) + x * (A(x) + B(x)) - A(x) * B(x) - (A(x)^2 - A(x^2)) / 2
3. Engine 3 (Exact Algebraic Jacobian Singularity Solver):
   Solves F_1(rho, A, B) = 0, F_2(rho, A, B) = 0, and
     (1 - B)^2 - (A - rho)*(1 - B) - B + rho*B/A = 0
   in 60-digit Decimal arithmetic to obtain the dominant branch point
   rho = 0.385463334104428020991481399... and exponential growth constant
   gamma = 1/rho = 2.594280471120203678059997055...
"""

from __future__ import annotations

from collections import deque
from decimal import Decimal, getcontext
import hashlib
import json
from pathlib import Path
from typing import Dict, List, Sequence, Tuple

CLAIMED_OEIS_02122_N1_17: Tuple[int, ...] = (
    1, 1, 1, 1, 2, 3, 6, 9, 19, 33, 72, 132, 295, 583, 1319, 2733, 6239
)

CPP_VERIFIED_N1_19: Tuple[int, ...] = (
    1, 1, 1, 1, 2, 3, 6, 9, 19, 33, 72, 132, 295, 583, 1319, 2733, 6239, 13436, 30929
)

OEIS_A000055_N1_19: Tuple[int, ...] = (
    1, 1, 1, 2, 3, 6, 11, 23, 47, 106, 235, 551, 1301, 3159, 7741, 19320, 48629, 123867, 317955
)

OEIS_A000081_N1_15: Tuple[int, ...] = (
    1, 1, 2, 4, 9, 20, 48, 115, 286, 719, 1842, 4766, 12486, 32973, 87811
)

# OEIS A000014: series-reduced (homeomorphically irreducible) unlabeled trees on n >= 1 vertices
OEIS_A000014_N1_17: Tuple[int, ...] = (
    1, 1, 0, 1, 1, 2, 2, 4, 5, 10, 14, 26, 42, 78, 132, 249, 445
)


def euler_transform(seq: Sequence[int], max_n: int) -> List[int]:
    """Compute M[0..max_n] where sum_{m>=0} M[m] x^m = prod_{k>=1} (1 - x^k)^(-seq[k])."""
    c = [0] * (max_n + 1)
    for d in range(1, max_n + 1):
        val = seq[d] if d < len(seq) else 0
        if val:
            dv = d * val
            for j in range(d, max_n + 1, d):
                c[j] += dv
    out = [0] * (max_n + 1)
    out[0] = 1
    for m in range(1, max_n + 1):
        acc = 0
        for j in range(1, m + 1):
            acc += c[j] * out[m - j]
        if acc % m != 0:
            raise ArithmeticError(f"Non-integral Euler transform at m={m}: {acc}/{m}")
        out[m] = acc // m
    return out


def compute_ogf_sequences(max_n: int) -> Dict[str, List[int]]:
    """Compute exact 1-indexed arrays (index 0 = 0) up to max_n in O(max_n^2) arithmetic operations."""
    if max_n < 1:
        raise ValueError("max_n must be >= 1")
    a_seq = [0] * (max_n + 1)
    b_seq = [0] * (max_n + 1)
    for n in range(1, max_n + 1):
        ma = euler_transform(a_seq, n - 1)
        mb = euler_transform(b_seq, n - 1)
        b_seq[n] = sum(a_seq[i] * mb[n - 1 - i] for i in range(1, n))
        if n == 1:
            a_seq[1] = 1
        else:
            acc = 0
            for i in range(0, n):
                ma_ge2 = ma[i] - (1 if i == 0 else 0) - a_seq[i]
                acc += ma_ge2 * mb[n - 1 - i]
            a_seq[n] = acc

    c_seq = [a_seq[n] + b_seq[n] for n in range(max_n + 1)]
    t_rooted = [0] * (max_n + 1)
    t_free = [0] * (max_n + 1)
    for n in range(1, max_n + 1):
        t_rooted[n] = a_seq[n] + a_seq[n - 1] + b_seq[n - 1]
        ab_conv = sum(a_seq[i] * b_seq[n - i] for i in range(1, n))
        aa_conv = sum(a_seq[i] * a_seq[n - i] for i in range(1, n))
        a_x2 = a_seq[n // 2] if n % 2 == 0 else 0
        if (aa_conv - a_x2) % 2 != 0:
            raise ArithmeticError(f"Parity violation in Otter edge correction at n={n}")
        t_free[n] = t_rooted[n] - ab_conv - (aa_conv - a_x2) // 2

    return {
        "A": a_seq,
        "B": b_seq,
        "C": c_seq,
        "T_rooted": t_rooted,
        "T": t_free,
    }


def simulate_2bootstrap(adj: Sequence[Sequence[int]], seeds: Sequence[int]) -> Tuple[bool, List[int]]:
    """Run synchronous/queue 2-neighbor bootstrap percolation from `seeds`.
    Returns (full_percolation, unpercolated_residual_vertices).
    """
    n = len(adj)
    infected = [False] * n
    neighbor_cnt = [0] * n
    q: deque[int] = deque()
    for s in seeds:
        if not infected[s]:
            infected[s] = True
            q.append(s)
    inf_total = len(q)
    while q:
        u = q.popleft()
        for w in adj[u]:
            if not infected[w]:
                neighbor_cnt[w] += 1
                if neighbor_cnt[w] >= 2:
                    infected[w] = True
                    inf_total += 1
                    q.append(w)
    residual = [v for v in range(n) if not infected[v]]
    return (inf_total == n, residual)


def enumerate_and_verify_brute_force(max_free_n: int = 13, max_rooted_n: int = 11) -> Dict[str, List[int]]:
    """Zero-dependency centroid-decomposition enumerator + BFS simulator + structural theorem checker."""
    limit_rooted = max(max_rooted_n, max_free_n // 2)
    rtrees: List[Tuple[int, Tuple[int, ...]]] = [(1, ())]
    by_size: List[List[int]] = [[] for _ in range(limit_rooted + 1)]
    by_size[1].append(0)

    def gen_multisets(rem: int, max_id: int, cur: List[int], target_n: int) -> None:
        if rem == 0:
            rid = len(rtrees)
            rtrees.append((target_n, tuple(cur)))
            by_size[target_n].append(rid)
            return
        max_s = min(rem, rtrees[max_id][0])
        for s in range(max_s, 0, -1):
            ids = by_size[s]
            for idx in range(len(ids) - 1, -1, -1):
                cid = ids[idx]
                if cid > max_id:
                    continue
                cur.append(cid)
                gen_multisets(rem - s, cid, cur, target_n)
                cur.pop()

    for sz in range(2, limit_rooted + 1):
        gen_multisets(sz - 1, len(rtrees) - 1, [], sz)

    def build_adj(rid: int, next_v: int, adj: List[List[int]], outdeg: List[int]) -> int:
        u = next_v
        next_v += 1
        children = rtrees[rid][1]
        outdeg[u] = len(children)
        for cid in children:
            v = next_v
            next_v = build_adj(cid, next_v, adj, outdeg)
            adj[u].append(v)
            adj[v].append(u)
        return next_v

    rooted_tot = [0]
    bf_a = [0]
    bf_b = [0]
    bf_t_rooted = [0]
    for n in range(1, max_rooted_n + 1):
        rooted_tot.append(len(by_size[n]))
        ca = cb = ctr = 0
        for rid in by_size[n]:
            adj: List[List[int]] = [[] for _ in range(n)]
            outdeg = [0] * n
            build_adj(rid, 0, adj, outdeg)
            free_leaves = [v for v in range(n) if len(adj[v]) <= 1]
            ok_tr, _ = simulate_2bootstrap(adj, free_leaves)
            if ok_tr:
                ctr += 1
            out0 = [v for v in range(n) if outdeg[v] == 0]
            ok_a, _ = simulate_2bootstrap(adj, out0)
            if ok_a:
                ca += 1
            else:
                adj_ext = [list(nei) for nei in adj] + [[0]]
                adj_ext[0].append(n)
                ok_b, _ = simulate_2bootstrap(adj_ext, out0 + [n])
                if ok_b:
                    cb += 1
        bf_a.append(ca)
        bf_b.append(cb)
        bf_t_rooted.append(ctr)

    free_tot = [0]
    bf_t_free = [0]
    series_reduced_tot = [0]
    for n in range(1, max_free_n + 1):
        tot = perc = sr_cnt = 0

        def check_free_tree(adj: List[List[int]]) -> None:
            nonlocal tot, perc, sr_cnt
            tot += 1
            leaves = [v for v in range(n) if len(adj[v]) <= 1]
            has_deg2 = any(len(adj[v]) == 2 for v in range(n))
            ok, residual = simulate_2bootstrap(adj, leaves)
            if not has_deg2:
                sr_cnt += 1
                if not ok:
                    raise AssertionError(f"Series-reduced tree failed to percolate at n={n}!")
            if ok:
                perc += 1
            else:
                res_set = set(residual)
                if len(res_set) < 2:
                    raise AssertionError(f"Obstruction size < 2 at n={n}: {residual}")
                for u in res_set:
                    if len(adj[u]) < 2:
                        raise AssertionError("Leaf found inside unpercolated obstruction")
                    out_edges = sum(1 for w in adj[u] if w not in res_set)
                    in_edges = sum(1 for w in adj[u] if w in res_set)
                    if out_edges > 1 or in_edges < 1:
                        raise AssertionError("Obstruction boundary/induced degree invariant violated")

        if n == 1:
            check_free_tree([[]])
        else:
            max_cs = (n - 1) // 2
            if max_cs >= 1:
                max_id = by_size[max_cs][-1]

                def dfs_uni(rem: int, mid: int, cur: List[int]) -> None:
                    if rem == 0:
                        adj: List[List[int]] = [[] for _ in range(n)]
                        outdeg = [0] * n
                        nv = 1
                        for cid in cur:
                            v = nv
                            nv = build_adj(cid, nv, adj, outdeg)
                            adj[0].append(v)
                            adj[v].append(0)
                        check_free_tree(adj)
                        return
                    ms = min(rem, rtrees[mid][0])
                    for s in range(ms, 0, -1):
                        ids = by_size[s]
                        for idx in range(len(ids) - 1, -1, -1):
                            cid = ids[idx]
                            if cid > mid:
                                continue
                            cur.append(cid)
                            dfs_uni(rem - s, cid, cur)
                            cur.pop()

                dfs_uni(n - 1, max_id, [])

            if n % 2 == 0:
                vec = by_size[n // 2]
                for i in range(len(vec)):
                    for j in range(i, len(vec)):
                        adj = [[] for _ in range(n)]
                        outdeg = [0] * n
                        r1 = 0
                        nv = build_adj(vec[i], 0, adj, outdeg)
                        r2 = nv
                        build_adj(vec[j], nv, adj, outdeg)
                        adj[r1].append(r2)
                        adj[r2].append(r1)
                        check_free_tree(adj)

        free_tot.append(tot)
        bf_t_free.append(perc)
        series_reduced_tot.append(sr_cnt)

    return {
        "free_total": free_tot,
        "series_reduced": series_reduced_tot,
        "T": bf_t_free,
        "rooted_total": rooted_tot,
        "A": bf_a,
        "B": bf_b,
        "T_rooted": bf_t_rooted,
    }


def solve_asymptotic_growth_constant(series_n: int = 120) -> Dict[str, str]:
    """Solve exact algebraic Jacobian singularity system in 60-digit Decimal arithmetic."""
    getcontext().prec = 60
    seqs = compute_ogf_sequences(series_n)
    a_seq, b_seq = seqs["A"], seqs["B"]

    def eval_higher_homotopic(xv: Decimal) -> Tuple[Decimal, Decimal]:
        sa = Decimal(0)
        sb = Decimal(0)
        xm = xv * xv
        for m in range(2, 85):
            va = Decimal(0)
            vb = Decimal(0)
            p = xm
            for k in range(1, series_n + 1):
                va += Decimal(a_seq[k]) * p
                vb += Decimal(b_seq[k]) * p
                p *= xm
                if p < Decimal("1e-55"):
                    break
            sa += va / Decimal(m)
            sb += vb / Decimal(m)
            xm *= xv
            if xm < Decimal("1e-55"):
                break
        return sa.exp(), sb.exp()

    x = Decimal("0.3855")
    av = sum((Decimal(a_seq[k]) * (x ** k) for k in range(1, 75)), Decimal(0))
    bv = sum((Decimal(b_seq[k]) * (x ** k) for k in range(1, 75)), Decimal(0))

    def residuals(xv: Decimal, a_cur: Decimal, b_cur: Decimal) -> List[Decimal]:
        ha, hb = eval_higher_homotopic(xv)
        u_val = a_cur.exp() * ha
        v_val = b_cur.exp() * hb
        f1 = a_cur - xv - xv * (u_val - 1 - a_cur) * v_val
        f2 = b_cur - xv * a_cur * v_val
        f3 = (1 - b_cur) ** 2 - (a_cur - xv) * (1 - b_cur) - b_cur + (xv * b_cur) / a_cur
        return [f1, f2, f3]

    eps = Decimal("1e-25")
    for _ in range(25):
        res = residuals(x, av, bv)
        jac = [[Decimal(0)] * 3 for _ in range(3)]
        cur = [x, av, bv]
        for col in range(3):
            perturbed = list(cur)
            perturbed[col] += eps
            r_pert = residuals(perturbed[0], perturbed[1], perturbed[2])
            for row in range(3):
                jac[row][col] = (r_pert[row] - res[row]) / eps
        mat = [jac[i] + [res[i]] for i in range(3)]
        for i in range(3):
            piv = max(range(i, 3), key=lambda r: abs(mat[r][i]))
            mat[i], mat[piv] = mat[piv], mat[i]
            for r in range(3):
                if r != i:
                    fac = mat[r][i] / mat[i][i]
                    for c in range(i, 4):
                        mat[r][c] -= fac * mat[i][c]
        dx = [mat[i][3] / mat[i][i] for i in range(3)]
        x -= dx[0]
        av -= dx[1]
        bv -= dx[2]
        if max(abs(d) for d in dx) < Decimal("1e-45"):
            break

    gamma = Decimal(1) / x
    return {
        "rho": f"{x:.35f}",
        "gamma": f"{gamma:.35f}",
        "A_rho": f"{av:.35f}",
        "B_rho": f"{bv:.35f}",
    }


def format_bfile(terms_1indexed: Sequence[int], max_n: int, header_comment: str) -> str:
    lines = [f"# {header_comment}"]
    for n in range(1, max_n + 1):
        lines.append(f"{n} {terms_1indexed[n]}")
    return "\n".join(lines) + "\n"


def main() -> int:
    seqs = compute_ogf_sequences(100)
    bf = enumerate_and_verify_brute_force(max_free_n=13, max_rooted_n=11)

    assert tuple(seqs["T"][1:18]) == CLAIMED_OEIS_02122_N1_17, "Claimed n=1..17 mismatch!"
    assert tuple(seqs["T"][1:20]) == CPP_VERIFIED_N1_19, "C++ n=1..19 mismatch!"
    assert bf["T"][1:14] == seqs["T"][1:14], "Engine 1 vs Engine 2 free tree mismatch!"
    assert bf["A"][1:12] == seqs["A"][1:12], "Engine 1 vs Engine 2 A(n) mismatch!"
    assert bf["B"][1:12] == seqs["B"][1:12], "Engine 1 vs Engine 2 B(n) mismatch!"
    assert bf["T_rooted"][1:12] == seqs["T_rooted"][1:12], "Engine 1 vs Engine 2 T_rooted(n) mismatch!"
    assert tuple(bf["free_total"][1:14]) == OEIS_A000055_N1_19[:13], "A000055 bijection failure!"
    assert tuple(bf["rooted_total"][1:12]) == OEIS_A000081_N1_15[:11], "A000081 bijection failure!"
    assert tuple(bf["series_reduced"][1:14]) == OEIS_A000014_N1_17[:13], "A000014 count failure!"

    asym = solve_asymptotic_growth_constant(100)
    self_sha256 = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()

    report = {
        "aday_id": "OEIS-02122-A33D2E-1",
        "hakem_ailesi": "carbon",
        "hesap": "mahmutmaho3169@gmail.com",
        "coi": 0,
        "karar": "ONAY",
        "kod_cikis_kodu": 0,
        "kod_sha256": self_sha256,
        "dogrulanan_terimler_n1_17": list(seqs["T"][1:18]),
        "uzatilan_terimler_n18_30": list(seqs["T"][18:31]),
        "companion_A_n1_20": list(seqs["A"][1:21]),
        "companion_T_rooted_n1_20": list(seqs["T_rooted"][1:21]),
        "asymptotics": asym,
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
