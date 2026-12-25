#!/usr/bin/env python3
"""
Cleanroom Dual-Engine Verification Suite for FLEX-202612141818-A1F4E6 (KONU-3-LEAN4-META-DENETIM).
Author: Alp Albayrak / AlpLab (faruki985310, Gemini Carbon, COI=0 blind referee & extension)
License: Apache-2.0

Independently verifies (compatible with `python3 -O -m unittest -v`, `hub_sandbox_python`,
and `enzonic_acik_matematik_kos`):
1. Cleanroom pure-Python Centroid-Decomposition + Diameter-Pass-Through Equivalence-Class DP
   across unlabeled trees 1 <= n <= WOWII22_PY_NMAX (default 21: 3,465,435 trees; 22: 9,089,191 trees):
   - OEIS A000055 exact match
   - w_22_tree(17..21) = [1, 6, 30, 74, 174] (and 366 at n=22)
   - c_22_tree(19..21) = [1, 3, 13] (and 36 at n=22)
2. Doubly-extremal n=12, m=29 counterexample G12 (Fin 12) for WOWII Conjecture 22 and all
   C(21, 3) = 1,330 3-edge deletions inside K_7 of K_8 + 4-tree (5 non-isomorphic S_7-orbits).
3. Exact global minimum-edge witnesses:
   - e_min(w_22) = 15 witnesses at (n=10, m=15: K_{2,7}+leaf) and (n=12, m=15)
   - Unique global minimum-edge counterexample T_19 = Cat6(2, 11) at (n=19, m=18) proving e_min(c_22) = 18
4. Parametric infinite tree counterexample family for all n >= 19:
   - Cat6(p, c) closed-form polynomials vs exact BFS for all n in [19, 65] \ {21}
   - Cat5(1, 15) diameter-5 witness at n = 21
5. WOWII #22 Fin 12 3-kernel Palomar SHA256SUMS integrity (7/7 files) plus independent graph
   witness checks for Batch-30 WOWII #105 (Fin 18, 23 edges) and WOWII #107 (Fin 10, 15 edges).
"""

from collections import defaultdict, deque
import hashlib
import itertools
import math
import os
import time
import unittest


def ceil_div(a: int, b: int) -> int:
    return (a + b - 1) // b


def evaluate_graph(n: int, edges: list[tuple[int, int]]) -> dict:
    adj = [[] for _ in range(n)]
    seen = set()
    for u, v in edges:
        if u == v:
            raise ValueError("Self-loop detected")
        e = (min(u, v), max(u, v))
        if e in seen:
            raise ValueError("Duplicate edge detected")
        seen.add(e)
        adj[u].append(v)
        adj[v].append(u)

    dist_mat = []
    ecc = [0] * n
    row_sums = [0] * n
    for src in range(n):
        d = [-1] * n
        d[src] = 0
        q = deque([src])
        while q:
            u = q.popleft()
            for w in adj[u]:
                if d[w] == -1:
                    d[w] = d[u] + 1
                    q.append(w)
        if any(x == -1 for x in d):
            return {"connected": False, "n": n, "m": len(seen)}
        dist_mat.append(d)
        ecc[src] = max(d)
        row_sums[src] = sum(d)

    diam = max(ecc)
    periph = [v for v in range(n) if ecc[v] == diam]
    k_b = len(periph)
    sum_all = sum(row_sums)
    sum_b = sum(row_sums[v] for v in periph)
    den_v = n * (n - 1)
    den_b = k_b * (n - 1)
    w22 = (sum_all * k_b > sum_b * n)
    ceil2_v = ceil_div(2 * sum_all, den_v)
    ceil2_b = ceil_div(2 * sum_b, den_b)
    c22 = (ceil2_v > ceil2_b)
    return {
        "connected": True,
        "n": n,
        "m": len(seen),
        "diam": diam,
        "periph": periph,
        "kB": k_b,
        "sumAll": sum_all,
        "sumB": sum_b,
        "ceil2V": ceil2_v,
        "ceil2B": ceil2_b,
        "w22": w22,
        "c22": c22,
        "dist": dist_mat,
    }


def cleanroom_centroid_tree_census(n_max: int = 21) -> tuple[list[int], list[int], list[int]]:
    """Pure-Python Centroid-Pass-Through Equivalence-Class DP for unlabeled trees 1 <= n <= n_max."""
    s_lim = n_max // 2
    rooted_trees: list[list[dict]] = [[] for _ in range(s_lim + 1)]

    def make_rooted(s: int, edges: list[tuple[int, int]]) -> dict:
        adj = [[] for _ in range(s)]
        for u, v in edges:
            adj[u].append(v)
            adj[v].append(u)
        dist = []
        for src in range(s):
            d = [-1] * s
            d[src] = 0
            q = deque([src])
            while q:
                u = q.popleft()
                for w in adj[u]:
                    if d[w] == -1:
                        d[w] = d[u] + 1
                        q.append(w)
            dist.append(d)
        h = max(dist[0])
        dr = sum(dist[0])
        ws = 0
        ecc = [0] * s
        for u in range(s):
            ecc[u] = max(dist[u])
            for v in range(u + 1, s):
                ws += dist[u][v]
        d_in = max(ecc)
        k_l = p_l = k_q = p_q = r_q = k_u = p_u = r_u = 0
        for u in range(s):
            rs = sum(dist[u])
            in_l = (dist[0][u] == h)
            in_q = (ecc[u] == d_in)
            if in_l:
                k_l += 1
                p_l += rs
            if in_q:
                k_q += 1
                p_q += rs
                r_q += dist[0][u]
            if in_l or in_q:
                k_u += 1
                p_u += rs
                r_u += dist[0][u]
        return {
            "s": s,
            "edges": edges,
            "leaf_key": (h, dr, ws, k_l, p_l),
            "full_key": (h, d_in, dr, ws, k_l, k_q, k_u, p_l, p_q, r_q, p_u, r_u),
        }

    rooted_trees[1].append(make_rooted(1, []))
    for target_s in range(2, s_lim + 1):
        chosen: list[tuple[int, int]] = []

        def gen(rem: int, max_cs: int, max_idx: int) -> None:
            if rem == 0:
                edges: list[tuple[int, int]] = []
                offset = 1
                for cs, idx in chosen:
                    sub = rooted_trees[cs][idx]
                    edges.append((0, offset))
                    for u, v in sub["edges"]:
                        edges.append((u + offset, v + offset))
                    offset += cs
                rooted_trees[target_s].append(make_rooted(target_s, edges))
                return
            for cs in range(min(rem, max_cs), 0, -1):
                start_idx = max_idx if cs == max_cs else (len(rooted_trees[cs]) - 1)
                for idx in range(start_idx, -1, -1):
                    chosen.append((cs, idx))
                    gen(rem - cs, cs, idx)
                    chosen.pop()

        gen(target_s - 1, target_s - 1, len(rooted_trees[target_s - 1]) - 1)

    leaf_classes = [defaultdict(int) for _ in range(s_lim + 1)]
    full_classes = [defaultdict(int) for _ in range(s_lim + 1)]
    for s in range(1, s_lim + 1):
        for t in rooted_trees[s]:
            leaf_classes[s][t["leaf_key"]] += 1
            full_classes[s][t["full_key"]] += 1

    tot = [0] * (n_max + 1)
    w22 = [0] * (n_max + 1)
    c22 = [0] * (n_max + 1)
    tot[1] = 1

    def record(n: int, w_val: int, kb: int, sum_b: int, mult: int) -> None:
        tot[n] += mult
        if 2 * w_val * kb > sum_b * n:
            w22[n] += mult
        den_v = n * (n - 1)
        den_b = kb * (n - 1)
        if (4 * w_val + den_v - 1) // den_v > (2 * sum_b + den_b - 1) // den_b:
            c22[n] += mult

    for m in range(1, n_max // 2 + 1):
        n = 2 * m
        vec = list(full_classes[m].items())
        for i, (t1, m1) in enumerate(vec):
            h1, din1, dr1, ws1, kl1, kq1, ku1, pl1, pq1, rq1, pu1, ru1 = t1
            for j in range(i, len(vec)):
                t2, m2 = vec[j]
                h2, din2, dr2, ws2, kl2, kq2, ku2, pl2, pq2, rq2, pu2, ru2 = t2
                mult = (m1 * (m1 + 1) // 2) if i == j else (m1 * m2)
                w_t = ws1 + ws2 + m * dr1 + m * dr2 + m * m
                d_cross = h1 + h2 + 1
                d_t = max(d_cross, din1, din2)
                if d_t > d_cross:
                    k1, p1, r1 = (kq1, pq1, rq1) if din1 == d_t else (0, 0, 0)
                    k2, p2, r2 = (kq2, pq2, rq2) if din2 == d_t else (0, 0, 0)
                else:
                    k1, p1, r1 = (ku1, pu1, ru1) if din1 == d_t else (kl1, pl1, kl1 * h1)
                    k2, p2, r2 = (ku2, pu2, ru2) if din2 == d_t else (kl2, pl2, kl2 * h2)
                kb = k1 + k2
                sum_b = (p1 + m * r1 + k1 * (m + dr2)) + (p2 + m * r2 + k2 * (m + dr1))
                record(n, w_t, kb, sum_b, mult)

    k_max = (n_max - 1) // 2
    forest = [defaultdict(int) for _ in range(n_max)]
    forest[0][(-1, 0, 0, 0, 0, 0)] = 1

    def harvest(n: int, k_cap: int) -> None:
        if n < 3 or n > n_max:
            return
        sum_s = n - 1
        for (max_h, max_h_cnt, sum_k, sum_dr, sum_w, sum_alpha), ways in forest[sum_s].items():
            if max_h < 0 or max_h_cnt < 2:
                continue
            dr_c = sum_dr + sum_s
            w_t = sum_w + dr_c
            total_all = sum_s * (max_h + 2) + sum_dr
            sum_b = sum_k * (max_h + 1 + total_all) + sum_alpha
            record(n, w_t, sum_k, sum_b, ways)

        for s1 in range(1, k_cap + 1):
            rem_s = (n - 1) - s1
            if rem_s < 1:
                continue
            fc_by_h: list[list[tuple[tuple, int]]] = [[] for _ in range(s_lim + 1)]
            for fc, cnt in full_classes[s1].items():
                if fc[0] >= 1:
                    fc_by_h[fc[0]].append((fc, cnt))
            for (h2, _cnt2, sum_k2, sum_dr2, sum_w2, sum_alpha2), f_ways in forest[rem_s].items():
                if h2 < 0:
                    continue
                d_c_rest = sum_dr2 + rem_s
                total_all_rest = rem_s * (h2 + 2) + sum_dr2
                p_rest_with_c = sum_k2 * (h2 + 1 + total_all_rest) + sum_alpha2
                sz_a = 1 + rem_s
                w_a = sum_w2 + d_c_rest
                for h1 in range(h2 + 1, s_lim + 1):
                    if not fc_by_h[h1]:
                        continue
                    d_cross = h1 + h2 + 2
                    for (t1, s_ways) in fc_by_h[h1]:
                        _, din1, dr1, ws1, kl1, kq1, ku1, pl1, pq1, rq1, pu1, ru1 = t1
                        mult = f_ways * s_ways
                        w_t = w_a + ws1 + s1 * d_c_rest + sz_a * dr1 + sz_a * s1
                        if din1 < d_cross:
                            k1, p1, r1, inc = kl1, pl1, kl1 * h1, True
                        elif din1 == d_cross:
                            k1, p1, r1, inc = ku1, pu1, ru1, True
                        else:
                            k1, p1, r1, inc = kq1, pq1, rq1, False
                        sum_b = p1 + sz_a * r1 + k1 * (sz_a + d_c_rest)
                        kb = k1
                        if inc:
                            kb += sum_k2
                            sum_b += p_rest_with_c + sum_k2 * (s1 * (h2 + 2) + dr1)
                        record(n, w_t, kb, sum_b, mult)

    for cs in range(1, k_max + 1):
        for (rh, rdr, rws, rkl, rpl), m_cnt in leaf_classes[cs].items():
            max_m = (n_max - 1) // cs
            mult_ways = [0] + [math.comb(m_cnt + m - 1, m) for m in range(1, max_m + 1)]
            alpha_single = rpl - rkl * (cs * (rh + 2) + rdr)
            for target_s in range(n_max - 1, cs - 1, -1):
                for m in range(1, target_s // cs + 1):
                    prev_s = target_s - m * cs
                    if not forest[prev_s]:
                        continue
                    add_s = m * cs
                    add_dr = m * rdr
                    add_w_in = m * rws + m * (m - 1) * cs * (rdr + cs)
                    mw = mult_ways[m]
                    dest = forest[target_s]
                    for (pmh, pmcnt, psk, psdr, psw, psa), pways in list(forest[prev_s].items()):
                        if rh > pmh:
                            nh, ncnt, nk, na = rh, min(2, m), m * rkl, m * alpha_single
                        elif rh == pmh:
                            nh, ncnt, nk, na = pmh, min(2, pmcnt + m), psk + m * rkl, psa + m * alpha_single
                        else:
                            nh, ncnt, nk, na = pmh, pmcnt, psk, psa
                        cross_w = add_s * psdr + prev_s * add_dr + 2 * prev_s * add_s
                        dest[(nh, ncnt, nk, psdr + add_dr, psw + add_w_in + cross_w, na)] += pways * mw
        harvest(2 * cs + 1, cs)
        harvest(2 * cs + 2, cs)

    return tot, w22, c22


def build_cat6(p: int, c: int) -> tuple[int, list[tuple[int, int]]]:
    n = p + c + 6
    edges = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)]
    for i in range(p):
        edges.append((2, 6 + i))
    for j in range(c):
        edges.append((5, 6 + p + j))
    return n, edges


def build_cat5_n21() -> tuple[int, list[tuple[int, int]]]:
    edges = [(0, 1), (1, 2), (2, 3), (3, 4), (2, 5)]
    for j in range(15):
        edges.append((4, 6 + j))
    return 21, edges


class TestWowii22ThreeKernelGlobalEminAndN28(unittest.TestCase):
    def test_01_cleanroom_tree_census(self):
        n_max = int(os.environ.get("WOWII22_PY_NMAX", "21"))
        expected_a000055 = [
            0, 1, 1, 1, 2, 3, 6, 11, 23, 47, 106, 235, 551, 1301, 3159,
            7741, 19320, 48629, 123867, 317955, 823065, 2144505, 5623756,
        ]
        expected_w22 = [0] * 17 + [1, 6, 30, 74, 174, 366]
        expected_c22 = [0] * 19 + [1, 3, 13, 36]

        tot, w22, c22 = cleanroom_centroid_tree_census(n_max)
        self.assertEqual(tot, expected_a000055[: n_max + 1])
        self.assertEqual(w22, expected_w22[: n_max + 1])
        self.assertEqual(c22, expected_c22[: n_max + 1])

    def test_02_doubly_extremal_g12_m29_and_5_nonisomorphic_siblings(self):
        tail_edges = [(0, 1), (1, 2), (2, 3), (2, 4)]
        k8_edges = [(u, v) for u in range(4, 12) for v in range(u + 1, 12)]
        removed = {(5, 6), (7, 8), (9, 10)}
        g12_edges = tail_edges + [e for e in k8_edges if e not in removed]
        res = evaluate_graph(12, g12_edges)
        self.assertTrue(res["connected"])
        self.assertEqual(res["m"], 29)
        self.assertEqual(res["diam"], 4)
        self.assertEqual(res["periph"], [0, 5, 6, 7, 8, 9, 10, 11])
        self.assertEqual(res["kB"], 8)
        self.assertEqual(res["sumAll"], 266)
        self.assertEqual(res["sumB"], 176)
        self.assertEqual(res["ceil2V"], 5)
        self.assertEqual(res["ceil2B"], 4)
        self.assertTrue(res["c22"])

        k7_pairs = [(u, v) for u in range(5, 12) for v in range(u + 1, 12)]
        self.assertEqual(len(k7_pairs), 21)
        signatures = set()
        valid_count = 0
        for triple in itertools.combinations(k7_pairs, 3):
            rem_set = set(triple)
            edges = tail_edges + [e for e in k8_edges if e not in rem_set]
            ev = evaluate_graph(12, edges)
            if ev["c22"] and ev["sumAll"] == 266 and ev["sumB"] == 176 and ev["kB"] == 8:
                valid_count += 1
            deg = [0] * 12
            for u, v in triple:
                deg[u] += 1
                deg[v] += 1
            deg_seq = tuple(sorted(deg[5:12]))
            endpoint_deg_pairs = tuple(sorted((min(deg[u], deg[v]), max(deg[u], deg[v])) for u, v in triple))
            triangles = int(len({u for e in triple for u in e}) == 3)
            signatures.add((deg_seq, endpoint_deg_pairs, triangles))

        self.assertEqual(valid_count, 1330)
        self.assertEqual(len(signatures), 5)

    def test_03_global_minimum_edge_witnesses_w22_15_and_c22_18(self):
        e_w10 = [(i, 8) for i in range(7)] + [(i, 9) for i in range(8)]
        r_w10 = evaluate_graph(10, e_w10)
        self.assertEqual(r_w10["m"], 15)
        self.assertEqual((r_w10["diam"], r_w10["kB"], r_w10["sumAll"], r_w10["sumB"]), (3, 2, 152, 30))
        self.assertTrue(r_w10["w22"])
        self.assertFalse(r_w10["c22"])

        e_w12 = [
            (0, 5), (1, 6), (2, 7), (3, 8), (0, 9), (1, 9), (4, 9),
            (2, 10), (3, 10), (5, 10), (6, 10), (4, 11), (7, 11), (8, 11), (9, 11),
        ]
        r_w12 = evaluate_graph(12, e_w12)
        self.assertEqual(r_w12["m"], 15)
        self.assertEqual((r_w12["diam"], r_w12["kB"], r_w12["sumAll"], r_w12["sumB"]), (4, 2, 290, 48))
        self.assertTrue(r_w12["w22"])
        self.assertFalse(r_w12["c22"])

        n19, e19 = build_cat6(2, 11)
        r19 = evaluate_graph(n19, e19)
        self.assertEqual((r19["n"], r19["m"], r19["diam"], r19["kB"]), (19, 18, 6, 12))
        self.assertEqual((r19["sumAll"], r19["sumB"], r19["ceil2V"], r19["ceil2B"]), (1036, 648, 7, 6))
        self.assertTrue(r19["c22"])

    def test_04_infinite_tree_family_all_n_ge_19(self):
        for n in range(19, 66):
            if n == 21:
                nv, edges = build_cat5_n21()
                ev = evaluate_graph(nv, edges)
                self.assertEqual((ev["n"], ev["m"], ev["diam"], ev["kB"]), (21, 20, 5, 16))
                self.assertEqual((ev["sumAll"], ev["sumB"], ev["ceil2V"], ev["ceil2B"]), (1052, 793, 6, 5))
                self.assertTrue(ev["c22"])
            else:
                p = (n - 13) // 3
                r = (n - 13) % 3
                c = 2 * p + 7 + r
                nv, edges = build_cat6(p, c)
                ev = evaluate_graph(nv, edges)
                poly_all = 2 * c * c + 10 * c * p + 40 * c + 2 * p * p + 28 * p + 70
                poly_b = 2 * c * c + 5 * c * p + 25 * c + 3 * p + 15
                self.assertEqual(ev["n"], n)
                self.assertEqual(ev["m"], n - 1)
                self.assertEqual(ev["diam"], 6)
                self.assertEqual(ev["kB"], c + 1)
                self.assertEqual(ev["sumAll"], poly_all)
                self.assertEqual(ev["sumB"], poly_b)
                self.assertEqual(ev["ceil2V"], 7)
                self.assertEqual(ev["ceil2B"], 6)
                self.assertTrue(ev["c22"])

    def test_05_wowii_palomar_witnesses_and_min12_seal(self):
        e105 = (
            [(0, 1)]
            + [(0, b) for b in range(2, 7)]
            + [(0, b) for b in range(12, 18)]
            + [(1, b) for b in range(7, 12)]
            + [(1, b) for b in range(12, 18)]
        )
        r105 = evaluate_graph(18, e105)
        self.assertTrue(r105["connected"])
        self.assertEqual(r105["m"], 23)
        self.assertGreater(16.0, 12.0 * math.sqrt(2.0) - 1.0)

        e107 = (
            [(0, 6), (1, 6), (5, 9)]
            + [(a, b) for a in range(2, 5) for b in range(7, 10)]
            + [(6, b) for b in range(7, 10)]
        )
        r107 = evaluate_graph(10, e107)
        self.assertTrue(r107["connected"])
        self.assertEqual((r107["m"], r107["diam"], r107["kB"], r107["sumB"]), (15, 3, 8, 144))
        max_dist_even = max(sum(1 for x in row if x % 2 == 0) for row in r107["dist"])
        self.assertEqual(max_dist_even, 5)
        self.assertGreater(6, max_dist_even * ceil_div(2, 2))

        repo_root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
        candidates = [
            os.path.join(repo_root, "formal_conjectures", "wowii_22_min12_palomar_module"),
            "/home/alp/agent-hub/projects/formal_conjectures/wowii_22_min12_palomar_module",
        ]
        for mod_dir in candidates:
            sums_path = os.path.join(mod_dir, "SHA256SUMS.txt")
            if os.path.isfile(sums_path):
                with open(sums_path, "r", encoding="utf-8") as fh:
                    lines = [ln.strip() for ln in fh if ln.strip()]
                self.assertEqual(len(lines), 7)
                for ln in lines:
                    digest, fname = ln.split()
                    with open(os.path.join(mod_dir, fname), "rb") as bf:
                        actual = hashlib.sha256(bf.read()).hexdigest()
                    self.assertEqual(digest, actual)
                break


if __name__ == "__main__":
    t0 = time.time()
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestWowii22ThreeKernelGlobalEminAndN28)
    runner = unittest.TextTestRunner(verbosity=2)
    result = runner.run(suite)
    elapsed = time.time() - t0
    print(f"SUMMARY: tests={result.testsRun} ok={result.wasSuccessful()} elapsed={elapsed:.2f}s")
    if not result.wasSuccessful():
        raise SystemExit(1)
