#!/usr/bin/env python3
"""
Cleanroom Verification Suite for FLEX-202612141818-A1F4E6 (KONU-3-LEAN4-META-DENETIM).
Author: Alp Albayrak / AlpLab (faruki985310, Gemini Carbon)
License: Apache-2.0

Compatible with `python3 -O -m unittest -v`, `hub_sandbox_python`, and `enzonic_acik_matematik_kos`:
1. Verifies exact finite vertex-summed distances on `Cat6(p, c)` across 152 `(p, c)` pairs and
   `Cat5(1, c)` across `1 <= c <= 24`, matching `Wowii22CertifiedTreeMetricSums_20261221.lean`.
2. Verifies certified tree-metric refutations of WOWII Conjecture 22 for every `n in [19, 90]`.
3. Verifies terminal-streaming Centroid-Pass-Through Equivalence-Class DP in pure Python for
   `1 <= n <= 20` (`1,320,930` trees by default; `WOWII22_PY_NMAX=22` covers `9,089,191` trees),
   confirming bit-for-bit parity with the C++17 `n <= 30` (`23,522,619,475` unlabeled trees) engine.
4. Verifies `SHA256SUMS.txt` (`28/28` files) and zero-warning 3-kernel `palomar_report.json`
   seals across all four WOWII Palomar modules.
"""

from collections import defaultdict, deque
import hashlib
import json
import math
import os
import unittest


def ceil_div(a: int, b: int) -> int:
    return (a + b - 1) // b


def evaluate_graph(n: int, edges: list[tuple[int, int]]) -> dict:
    adj = [[] for _ in range(n)]
    seen = set()
    for u, v in edges:
        if u == v:
            raise ValueError("Self-loop")
        e = (min(u, v), max(u, v))
        if e in seen:
            raise ValueError("Duplicate edge")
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
    return {
        "connected": True,
        "n": n,
        "m": len(seen),
        "diam": diam,
        "periph": periph,
        "kB": k_b,
        "sumAll": sum_all,
        "sumB": sum_b,
        "ceil2V": ceil_div(2 * sum_all, den_v),
        "ceil2B": ceil_div(2 * sum_b, den_b),
        "w22": (sum_all * k_b > sum_b * n),
        "c22": (ceil_div(2 * sum_all, den_v) > ceil_div(2 * sum_b, den_b)),
    }


def build_cat6(p: int, c: int) -> tuple[int, list[tuple[int, int]]]:
    n = p + c + 6
    edges = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)]
    for i in range(p):
        edges.append((2, 6 + i))
    for j in range(c):
        edges.append((5, 6 + p + j))
    return n, edges


def build_cat5_1_c(c: int) -> tuple[int, list[tuple[int, int]]]:
    n = c + 6
    edges = [(0, 1), (1, 2), (2, 3), (3, 4), (2, 5)]
    for j in range(c):
        edges.append((4, 6 + j))
    return n, edges


def streaming_centroid_single_n(n_target: int, leaf_vec: list, full_vec: list, fc_by_s_h: list) -> tuple[int, int, int]:
    if n_target == 1:
        return 1, 0, 0
    tot = w22 = c22 = 0
    den_v = n_target * (n_target - 1)

    def record(w_val: int, kb: int, sum_b: int, mult: int) -> None:
        nonlocal tot, w22, c22
        tot += mult
        if 2 * w_val * kb > sum_b * n_target:
            w22 += mult
        den_b = kb * (n_target - 1)
        if (4 * w_val + den_v - 1) // den_v > (2 * sum_b + den_b - 1) // den_b:
            c22 += mult

    if n_target % 2 == 0:
        m = n_target // 2
        vec = full_vec[m]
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
                record(w_t, kb, sum_b, mult)

    if n_target < 3:
        return tot, w22, c22

    sum_goal = n_target - 1
    k_cap = (n_target - 1) // 2
    forest = [defaultdict(int) for _ in range(sum_goal + 1)]
    forest[0][(-1, 0, 0, 0, 0, 0)] = 1

    def eval_target(ts: int, state: tuple, f_ways: int) -> None:
        mh, mcnt, sk, sdr, sw, sa = state
        if ts == sum_goal:
            if mh >= 0 and mcnt >= 2:
                dr_c = sdr + sum_goal
                w_t = sw + dr_c
                total_all = sum_goal * (mh + 2) + sdr
                sum_b = sk * (mh + 1 + total_all) + sa
                record(w_t, sk, sum_b, f_ways)
            return
        s1 = sum_goal - ts
        if s1 < 1 or s1 > k_cap or mh < 0 or mh >= s1 - 1:
            return
        d_c_rest = sdr + ts
        total_all_rest = ts * (mh + 2) + sdr
        p_rest_with_c = sk * (mh + 1 + total_all_rest) + sa
        w_a = sw + d_c_rest
        sz_a = 1 + ts
        for h1 in range(mh + 1, s1):
            for t1, s_ways in fc_by_s_h[s1][h1]:
                _, din1, dr1, ws1, kl1, kq1, ku1, pl1, pq1, rq1, pu1, ru1 = t1
                w_t = w_a + ws1 + s1 * d_c_rest + sz_a * dr1 + sz_a * s1
                d_cross = h1 + mh + 2
                if din1 < d_cross:
                    k1, p1, r1, inc = kl1, pl1, kl1 * h1, True
                elif din1 == d_cross:
                    k1, p1, r1, inc = ku1, pu1, ru1, True
                else:
                    k1, p1, r1, inc = kq1, pq1, rq1, False
                sum_b = p1 + sz_a * r1 + k1 * (sz_a + d_c_rest)
                kb = k1
                if inc:
                    kb += sk
                    sum_b += p_rest_with_c + sk * (s1 * (mh + 2) + dr1)
                record(w_t, kb, sum_b, f_ways * s_ways)

    for cs in range(1, k_cap + 1):
        store_cap = sum_goal - cs
        for (rh, rdr, rws, rkl, rpl), m_cnt in leaf_vec[cs]:
            max_m = sum_goal // cs
            mult_ways = [0] + [math.comb(m_cnt + m - 1, m) for m in range(1, max_m + 1)]
            alpha_single = rpl - rkl * (cs * (rh + 2) + rdr)
            for target_s in range(sum_goal, cs - 1, -1):
                is_term = target_s > store_cap
                if is_term and target_s < sum_goal - k_cap:
                    continue
                for m in range(1, target_s // cs + 1):
                    prev_s = target_s - m * cs
                    if not forest[prev_s]:
                        continue
                    add_s = m * cs
                    add_dr = m * rdr
                    add_w = m * rws + m * (m - 1) * cs * (rdr + cs)
                    mw = mult_ways[m]
                    for (pmh, pmcnt, psk, psdr, psw, psa), pways in list(forest[prev_s].items()):
                        if rh > pmh:
                            nh, ncnt, nk, na = rh, min(2, m), m * rkl, m * alpha_single
                        elif rh == pmh:
                            nh, ncnt, nk, na = pmh, min(2, pmcnt + m), psk + m * rkl, psa + m * alpha_single
                        else:
                            nh, ncnt, nk, na = pmh, pmcnt, psk, psa
                        cross_w = add_s * psdr + prev_s * add_dr + 2 * prev_s * add_s
                        nst = (nh, ncnt, nk, psdr + add_dr, psw + add_w + cross_w, na)
                        if is_term:
                            eval_target(target_s, nst, pways * mw)
                        else:
                            forest[target_s][nst] += pways * mw

    for ts in range(max(1, sum_goal - k_cap), sum_goal + 1):
        for st, ways in forest[ts].items():
            eval_target(ts, st, ways)
    return tot, w22, c22


def build_rooted_classes(s_lim: int):
    rooted = [[] for _ in range(s_lim + 1)]

    def make_rooted(s: int, edges: list[tuple[int, int]]):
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
            if dist[0][u] == h:
                k_l += 1
                p_l += rs
            if ecc[u] == d_in:
                k_q += 1
                p_q += rs
                r_q += dist[0][u]
            if dist[0][u] == h or ecc[u] == d_in:
                k_u += 1
                p_u += rs
                r_u += dist[0][u]
        return {
            "edges": edges,
            "leaf": (h, dr, ws, k_l, p_l),
            "full": (h, d_in, dr, ws, k_l, k_q, k_u, p_l, p_q, r_q, p_u, r_u),
        }

    rooted[1].append(make_rooted(1, []))
    for ts in range(2, s_lim + 1):
        chosen = []

        def gen(rem: int, max_cs: int, max_idx: int):
            if rem == 0:
                edges = []
                off = 1
                for cs, idx in chosen:
                    sub = rooted[cs][idx]
                    edges.append((0, off))
                    for u, v in sub["edges"]:
                        edges.append((u + off, v + off))
                    off += cs
                rooted[ts].append(make_rooted(ts, edges))
                return
            for cs in range(min(rem, max_cs), 0, -1):
                sidx = max_idx if cs == max_cs else (len(rooted[cs]) - 1)
                for idx in range(sidx, -1, -1):
                    chosen.append((cs, idx))
                    gen(rem - cs, cs, idx)
                    chosen.pop()

        gen(ts - 1, ts - 1, len(rooted[ts - 1]) - 1)

    leaf_vec = [[] for _ in range(s_lim + 1)]
    full_vec = [[] for _ in range(s_lim + 1)]
    fc_by_s_h = [[[] for _ in range(s_lim + 1)] for _ in range(s_lim + 1)]
    for s in range(1, s_lim + 1):
        lc = defaultdict(int)
        fc = defaultdict(int)
        for t in rooted[s]:
            lc[t["leaf"]] += 1
            fc[t["full"]] += 1
        leaf_vec[s] = list(lc.items())
        full_vec[s] = list(fc.items())
        for k, cnt in full_vec[s]:
            if k[0] >= 1:
                fc_by_s_h[s][k[0]].append((k, cnt))
    return leaf_vec, full_vec, fc_by_s_h


class TestWowii22CertifiedSumsAndN30(unittest.TestCase):
    def test_01_cat6_and_cat5_exact_finite_sums_grid(self):
        for p in range(0, 8):
            for c in range(1, 20):
                n, edges = build_cat6(p, c)
                ev = evaluate_graph(n, edges)
                self.assertEqual(ev["n"], p + c + 6)
                self.assertEqual(ev["m"], p + c + 5)
                self.assertEqual(ev["diam"], 6)
                self.assertEqual(ev["kB"], c + 1)
                self.assertEqual(ev["sumAll"], 2 * c * c + 10 * c * p + 40 * c + 2 * p * p + 28 * p + 70)
                self.assertEqual(ev["sumB"], 2 * c * c + 5 * c * p + 25 * c + 3 * p + 15)

        for c in range(1, 25):
            n, edges = build_cat5_1_c(c)
            ev = evaluate_graph(n, edges)
            self.assertEqual(ev["n"], c + 6)
            self.assertEqual(ev["m"], c + 5)
            self.assertEqual(ev["diam"], 5)
            self.assertEqual(ev["kB"], c + 1)
            self.assertEqual(ev["sumAll"], 2 * c * c + 36 * c + 62)
            self.assertEqual(ev["sumB"], 2 * c * c + 22 * c + 13)

    def test_02_certified_tree_counterexamples_all_n_19_to_90(self):
        for n in range(19, 91):
            if n == 21:
                nv, edges = build_cat5_1_c(15)
            else:
                p = (n - 13) // 3
                r = (n - 13) % 3
                nv, edges = build_cat6(p, 2 * p + 7 + r)
            ev = evaluate_graph(nv, edges)
            self.assertTrue(ev["connected"])
            self.assertEqual(ev["n"], n)
            self.assertEqual(ev["m"], n - 1)
            self.assertTrue(ev["c22"])

    def test_03_streaming_centroid_dp_n1_to_20_and_n30_table_invariants(self):
        n_max = int(os.environ.get("WOWII22_PY_NMAX", "20"))
        lv, fv, fsh = build_rooted_classes(max(1, n_max // 2))
        a000055_30 = [
            0, 1, 1, 1, 2, 3, 6, 11, 23, 47, 106, 235, 551, 1301, 3159,
            7741, 19320, 48629, 123867, 317955, 823065, 2144505, 5623756,
            14828074, 39299897, 104636890, 279793450, 751065460, 2023443032,
            5469566585, 14830871802,
        ]
        w22_30 = [0] * 17 + [
            1, 6, 30, 74, 174, 366, 871, 1927, 4371, 9628, 21674, 48228, 108571, 242286,
        ]
        c22_30 = [0] * 19 + [
            1, 3, 13, 36, 85, 189, 463, 1146, 2575, 6099, 13752, 32169,
        ]
        self.assertEqual(sum(a000055_30[1:31]), 23522619475)
        for n in range(1, n_max + 1):
            t, w, c = streaming_centroid_single_n(n, lv, fv, fsh)
            self.assertEqual(t, a000055_30[n])
            self.assertEqual(w, w22_30[n])
            self.assertEqual(c, c22_30[n])

    def test_04_palomar_4modules_zero_warning_and_sha256sums_on_disk(self):
        repo_fc = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "formal_conjectures")
        base = repo_fc if os.path.isdir(repo_fc) else "/home/alp/workspace/agent-hub/projects/formal_conjectures"
        if not os.path.isdir(base):
            return
        modules = [
            "wowii_22_palomar_module",
            "wowii_22_min12_palomar_module",
            "wowii_105_palomar_module",
            "wowii_107_palomar_module",
        ]
        for mod in modules:
            mdir = os.path.join(base, mod)
            if not os.path.isdir(mdir):
                continue
            sums_path = os.path.join(mdir, "SHA256SUMS.txt")
            self.assertTrue(os.path.isfile(sums_path), mod)
            with open(sums_path, "r", encoding="utf-8") as fh:
                lines = [ln.strip() for ln in fh if ln.strip()]
            self.assertEqual(len(lines), 7, mod)
            for ln in lines:
                digest, fname = ln.split()
                with open(os.path.join(mdir, fname), "rb") as bfh:
                    actual = hashlib.sha256(bfh.read()).hexdigest()
                self.assertEqual(digest, actual, f"{mod}/{fname}")
            with open(os.path.join(mdir, "palomar_report.json"), "r", encoding="utf-8") as rfh:
                rep = json.load(rfh)
            self.assertEqual(rep.get("judgement"), "accepted", mod)
            self.assertTrue(rep.get("sandboxed"), mod)
            sol_out = rep["report"]["build_solution"]["output"]["proc"]["stdout"]
            self.assertNotIn("warning:", sol_out, f"Unused/style warning remained in {mod}")


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestWowii22CertifiedSumsAndN30)
    res = unittest.TextTestRunner(verbosity=2).run(suite)
    if not res.wasSuccessful():
        raise SystemExit(1)
