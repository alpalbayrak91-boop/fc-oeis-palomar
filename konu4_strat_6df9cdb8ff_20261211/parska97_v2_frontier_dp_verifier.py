"""
Independent v2 frontier bitmask DP and algebraic verifier for STRAT-6DF9CDB8FF (parska97).
Extends exact graph-level verification from n=9 (36 vertices, 45 edges) to n=20
(80 vertices, 100 edges) via vertex-elimination frontier bitmask DP directly on the
raw adjacency list (completely independent of both branch-and-bound and 9x9 transfer matrix).
Also verifies n=1..50 against 9x9 transfer matrix T9/P9 and rational OGFs S(x), A(x),
runs a counterexample search over n=0..10000 for mod-8 period-14 and mod-16 non-divisibility,
and emits OEIS b-files for M_n (n=3..50) and a_n (n=1..50).
"""
from __future__ import annotations

import datetime as dt
import hashlib
import json
import math
import time
from pathlib import Path

OUT_DIR = Path("/home/alp/agent-hub/projects/konu4_strat_6df9cdb8ff_20261211")


def build_raw_graph(n: int, mobius: bool) -> tuple[int, list[tuple[int, int]]]:
    edges: list[tuple[int, int]] = []
    for i in range(n):
        u, v, x, y = 4 * i, 4 * i + 1, 4 * i + 2, 4 * i + 3
        nxt = (i + 1) % n
        un, xn = 4 * nxt, 4 * nxt + 2
        edges.append((u, x))
        edges.append((u, v))
        edges.append((x, y))
        if mobius and i == n - 1:
            edges.append((v, xn))
            edges.append((y, un))
        else:
            edges.append((v, un))
            edges.append((y, xn))
    return 4 * n, edges


def count_maximal_matchings_frontier_dp(num_v: int, edges: list[tuple[int, int]]) -> int:
    adj_future: list[list[int]] = [[] for _ in range(num_v)]
    for a, b in edges:
        lo, hi = (a, b) if a < b else (b, a)
        adj_future[lo].append(hi)
    dp: dict[tuple[int, int], int] = {(0, 0): 1}
    for v in range(num_v):
        v_bit = 1 << v
        fut = adj_future[v]
        fut_mask = 0
        for w in fut:
            fut_mask |= 1 << w
        ndp: dict[tuple[int, int], int] = {}
        for (matched, forced), cnt in dp.items():
            is_m = (matched & v_bit) != 0
            is_f = (forced & v_bit) != 0
            m_rem = matched & ~v_bit
            f_rem = forced & ~v_bit
            if is_m:
                key = (m_rem, f_rem)
                ndp[key] = ndp.get(key, 0) + cnt
            else:
                if not is_f:
                    new_f = f_rem | (fut_mask & ~m_rem)
                    key = (m_rem, new_f)
                    ndp[key] = ndp.get(key, 0) + cnt
                for w in fut:
                    w_bit = 1 << w
                    if (m_rem & w_bit) == 0:
                        new_m = m_rem | w_bit
                        new_f = f_rem & ~w_bit
                        key = (new_m, new_f)
                        ndp[key] = ndp.get(key, 0) + cnt
        dp = ndp
    return dp.get((0, 0), 0)


def build_T9_P9() -> tuple[list[list[int]], list[list[int]]]:
    T9 = [[0] * 9 for _ in range(9)]
    for su in range(3):
        for sx in range(3):
            row = 3 * su + sx
            for mask in range(32):
                e0, e1, e2, e3, e4 = [(mask >> k) & 1 for k in range(5)]
                du, dx, dv, dy = e0 + e1, e0 + e3, e1 + e2, e3 + e4
                if du > 1 or dx > 1 or dv > 1 or dy > 1:
                    continue
                if (su == 0 and du > 0) or (su == 2 and du == 0):
                    continue
                if (sx == 0 and dx > 0) or (sx == 2 and dx == 0):
                    continue
                uc = (su == 0) or (du == 1)
                xc = (sx == 0) or (dx == 1)
                if (not uc and not xc) or (dv == 0 and not uc) or (dy == 0 and not xc):
                    continue
                sun = 0 if e2 else (2 if dv == 0 else 1)
                sxn = 0 if e4 else (2 if dy == 0 else 1)
                T9[row][3 * sun + sxn] += 1
    P9 = [[1 if (3 * (i % 3) + (i // 3)) == j else 0 for j in range(9)] for i in range(9)]
    return T9, P9


def mat_mul(A: list[list[int]], B: list[list[int]]) -> list[list[int]]:
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def mat_pow(A: list[list[int]], e: int) -> list[list[int]]:
    n = len(A)
    R = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    B = [r[:] for r in A]
    while e > 0:
        if e & 1:
            R = mat_mul(R, B)
        B = mat_mul(B, B)
        e >>= 1
    return R


def tr(A: list[list[int]]) -> int:
    return sum(A[i][i] for i in range(len(A)))


def ogf(num: list[int], den: list[int], max_n: int) -> list[int]:
    c = [0] * (max_n + 1)
    for n in range(max_n + 1):
        v = num[n] if n < len(num) else 0
        for k in range(1, min(len(den), n + 1)):
            v -= den[k] * c[n - k]
        c[n] = v
    return c


def main() -> None:
    T9, P9 = build_T9_P9()
    I9 = [[1 if i == j else 0 for j in range(9)] for i in range(9)]
    assert mat_mul(P9, T9) == mat_mul(T9, P9)
    assert mat_mul(P9, P9) == I9

    B_tr, M_tr, a_tr, s_tr = {}, {}, {}, {}
    for n in range(1, 51):
        Tn = mat_pow(T9, n)
        bn = tr(Tn)
        mn = tr(mat_mul(P9, Tn))
        assert (bn - mn) % 2 == 0
        B_tr[n], M_tr[n] = bn, mn
        a_tr[n] = (bn - mn) // 2
        s_tr[n] = (bn + mn) // 2

    S_ogf = ogf([0, 4, 0, 0, 4, 5], [1, -4, 0, 0, -1, -1], 50)
    A_ogf = ogf([0, 1, -4, 3], [1, -1, 2, -1], 50)
    for n in range(1, 51):
        assert S_ogf[n] == s_tr[n]
        assert A_ogf[n] == a_tr[n]

    frontier_rows = []
    for n in range(3, 21):
        t0 = time.perf_counter()
        nv, ec = build_raw_graph(n, False)
        bn = count_maximal_matchings_frontier_dp(nv, ec)
        _, em = build_raw_graph(n, True)
        mn = count_maximal_matchings_frontier_dp(nv, em)
        el = round(time.perf_counter() - t0, 4)
        assert bn == B_tr[n] and mn == M_tr[n], f"Mismatch at n={n}"
        frontier_rows.append(
            {
                "n": n,
                "vertices": nv,
                "edges": len(ec),
                "B_n_frontier_dp": bn,
                "B_n_transfer": B_tr[n],
                "M_n_frontier_dp": mn,
                "M_n_transfer": M_tr[n],
                "Delta_n": bn - mn,
                "a_n": (bn - mn) // 2,
                "match": True,
                "elapsed_sec": el,
            }
        )

    a_10k = [3, 1, -3]
    for _ in range(3, 10001):
        a_10k.append(a_10k[-1] - 2 * a_10k[-2] + a_10k[-3])
    cyc8 = [3, 1, 5, 6, 5, 6, 2, 3, 5, 1, 2, 5, 2, 2]
    assert all(a_10k[n] % 8 == cyc8[n % 14] for n in range(10001))
    assert all(a_10k[n] % 8 not in (0, 4, 7) for n in range(10001))
    assert all((2 * a_10k[n]) % 16 not in (0, 8) for n in range(10001))
    assert all(a_10k[n] != 0 for n in range(10001))

    sign_changes = sum(1 for i in range(1, 10001) if (a_10k[i] > 0) != (a_10k[i - 1] > 0))
    rho = 1.32471795724474602596
    theta_over_pi = math.acos((rho - 1.0) / 2.0) / math.pi

    out = {
        "paket_kodu": "STRAT-6DF9CDB8FF",
        "hesap": "parska97",
        "version": "v2_frontier_dp_n3_20",
        "generated_at_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "algebraic_checks": {
            "P9_commutes_T9": True,
            "P9_involution": True,
            "S_ogf_matches_n1_50": True,
            "A_ogf_matches_n1_50": True,
            "mod8_period14_n0_10000": True,
            "mod8_never_0_4_7_n0_10000": True,
            "delta_mod16_never_0_8_n0_10000": True,
            "nonvanishing_n0_10000": True,
            "sign_change_density_10k": sign_changes / 10000.0,
            "theoretical_theta_over_pi": round(theta_over_pi, 10),
        },
        "frontier_dp_exact_n3_to_n20": frontier_rows,
        "sequences_n1_to_n20": {
            "B_n": [B_tr[n] for n in range(1, 21)],
            "M_n": [M_tr[n] for n in range(1, 21)],
            "Delta_n": [B_tr[n] - M_tr[n] for n in range(1, 21)],
            "a_n": [a_tr[n] for n in range(1, 21)],
            "s_n": [s_tr[n] for n in range(1, 21)],
        },
    }
    out_bytes = json.dumps(out, indent=2, ensure_ascii=False).encode("utf-8")
    res_path = OUT_DIR / "parska97_v2_frontier_dp_results.json"
    res_path.write_bytes(out_bytes)

    b_mn = "\n".join(f"{n} {M_tr[n]}" for n in range(3, 51)) + "\n"
    b_an = "\n".join(f"{n} {a_tr[n]}" for n in range(1, 51)) + "\n"
    (OUT_DIR / "b_mobius_nanobelt_Mn.txt").write_text(b_mn, encoding="utf-8")
    (OUT_DIR / "b_plastic_twist_an.txt").write_text(b_an, encoding="utf-8")

    print(f"Wrote {res_path} ({len(out_bytes)} B), sha256={hashlib.sha256(out_bytes).hexdigest()}")
    print(f"b_mobius_nanobelt_Mn.txt ({len(b_mn)} B), sha256={hashlib.sha256(b_mn.encode()).hexdigest()}")
    print(f"b_plastic_twist_an.txt ({len(b_an)} B), sha256={hashlib.sha256(b_an.encode()).hexdigest()}")


if __name__ == "__main__":
    main()
