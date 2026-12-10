"""Cleanroom COI=0 Carbon Blind Referee Verifier for OEIS-04904-D87F03-1..4 & Twin Sequences.

Independently written from scratch (zero producer/Neon code read or copied) for:
  - OEIS-04904-D87F03-3: A_EPI4NW(n) (n>=1), connected labeled seller-rooted diffusion
    networks on {0..n} admitting >= 1 strict critical diffusion broker.
  - OEIS-04904-D87F03-4: A_Root2Conn(n) (n>=1), connected labeled seller-rooted diffusion
    networks on {0..n} admitting 0 strict critical diffusion brokers.
  - OEIS-04904-D87F03-1: P_CritSep(n) (n>=1), connected labeled seller-rooted graphs on
    {0..n} in which bidder 1 separates bidder 2 from seller 0.
  - OEIS-04904-D87F03-2: A_CritPairs(n) (n>=1), total ordered pairs (c, w) of strict
    critical diffusion broker c and separated target bidder w across all C_{n+1} networks.
  - New Twin Sequences discovered during cleanroom decomposition:
    * A_UniqueBroker(n) (n>=1): connected labeled seller-rooted networks on {0..n} admitting
      EXACTLY ONE strict critical diffusion broker; EGF = x * B''(x) * exp(B'(x)) * (exp(B'(x)) - 1).
    * B_SingleBroker(n) (n>=1): connected labeled seller-rooted networks on {0..n} in which
      bidder 1 is a strict critical diffusion broker (cut-vertex); B_SingleBroker(n) = C_{n+1} - (2^n - 1)*C_n.
"""
from __future__ import annotations

import hashlib
import json
import math
import pathlib
import unittest
from fractions import Fraction
from typing import Dict, List, Tuple

CLAIMED_P_CRITSEP_1_10 = [
    0, 1, 7, 90, 1976, 73512, 4820968, 594910800, 145907761664, 72637381294848
]
CLAIMED_A_CRITPAIRS_1_10 = [
    0, 2, 42, 1080, 39520, 2205360, 202480656, 33315004800, 10505358839808, 6537364316536320
]
CLAIMED_A_EPI4NW_1_8 = [
    0, 2, 24, 440, 13920, 774144, 77301952, 14214924928
]
CLAIMED_A_ROOT2CONN_1_8 = [
    1, 2, 14, 288, 12784, 1092112, 174246640, 52081366144
]


def connected_labeled_graphs(max_m: int) -> List[int]:
    """Compute C_m = A001187(m) for 0 <= m <= max_m via rooted-component subtraction."""
    c = [0] * (max_m + 1)
    for m in range(1, max_m + 1):
        total = 1 << (m * (m - 1) // 2)
        disconnected = 0
        for k in range(1, m):
            disconnected += (
                math.comb(m - 1, k - 1)
                * c[k]
                * (1 << ((m - k) * (m - k - 1) // 2))
            )
        c[m] = total - disconnected
    return c


def engine_a_bitmask_bruteforce(n: int) -> Dict[str, int]:
    """Engine A: Exact 2^C(n+1,2) bitmask graph enumeration & vertex-deletion BFS from seller 0."""
    v_count = n + 1
    full_mask = (1 << v_count) - 1
    edge_list: List[Tuple[int, int]] = [
        (u, v) for u in range(v_count) for v in range(u + 1, v_count)
    ]
    m_edges = len(edge_list)

    p_critsep = 0
    a_critpairs = 0
    a_epi4nw = 0
    a_root2conn = 0
    a_uniquebroker = 0
    b_singlebroker = 0

    for g_mask in range(1 << m_edges):
        adj = [0] * v_count
        for idx, (u, v) in enumerate(edge_list):
            if (g_mask >> idx) & 1:
                adj[u] |= 1 << v
                adj[v] |= 1 << u

        visited = 1
        frontier = 1
        while frontier:
            lsb = frontier & -frontier
            u = lsb.bit_length() - 1
            frontier ^= lsb
            newly = adj[u] & ~visited
            visited |= newly
            frontier |= newly
        if visited != full_mask:
            continue

        broker_count = 0
        for c_node in range(1, v_count):
            c_bit = 1 << c_node
            vis_del = 1
            q_del = 1
            while q_del:
                lsb = q_del & -q_del
                u = lsb.bit_length() - 1
                q_del ^= lsb
                newly = adj[u] & ~(vis_del | c_bit)
                vis_del |= newly
                q_del |= newly
            separated_bidders = full_mask ^ vis_del ^ c_bit
            if separated_bidders:
                broker_count += 1
                a_critpairs += separated_bidders.bit_count()
                if c_node == 1:
                    b_singlebroker += 1
                    if n >= 2 and ((separated_bidders >> 2) & 1):
                        p_critsep += 1

        if broker_count == 0:
            a_root2conn += 1
        else:
            a_epi4nw += 1
            if broker_count == 1:
                a_uniquebroker += 1

    return {
        "P_CritSep": p_critsep,
        "A_CritPairs": a_critpairs,
        "A_EPI4NW": a_epi4nw,
        "A_Root2Conn": a_root2conn,
        "A_UniqueBroker": a_uniquebroker,
        "B_SingleBroker": b_singlebroker,
    }


def engine_b_pure_integer_dp(max_n: int) -> Dict[str, List[int]]:
    """Engine B: Pure-integer combinatorial Bell-partition & cut-component dynamic programming."""
    c = connected_labeled_graphs(max_n + 1)

    f_dp = [[0] * (max_n + 1) for _ in range(max_n + 1)]
    f_dp[0][0] = 1
    for n in range(1, max_n + 1):
        for t in range(1, n + 1):
            acc = 0
            for m in range(1, n - t + 2):
                acc += math.comb(n, m) * (m * c[m]) * f_dp[n - m][t - 1]
            f_dp[n][t] = acc

    u_single = [0] * (max_n + 1)
    b_block = [0] * (max_n + 2)
    for n in range(1, max_n + 1):
        wedge_rest = 0
        for s in range(1, n):
            wedge_rest += math.comb(n - 1, s - 1) * u_single[s] * c[n - s + 1]
        u_single[n] = c[n + 1] - wedge_rest

        compound_blocks = 0
        for t in range(1, n):
            num = b_block[t + 1] * f_dp[n][t]
            fact_t = math.factorial(t)
            assert num % fact_t == 0
            compound_blocks += num // fact_t
        b_block[n + 1] = u_single[n] - compound_blocks

    r2c = [0] * (max_n + 1)
    r2c[0] = 1
    for n in range(1, max_n + 1):
        acc = 0
        for k in range(1, n + 1):
            acc += math.comb(n - 1, k - 1) * b_block[k + 1] * r2c[n - k]
        r2c[n] = acc

    epi = [c[n + 1] - r2c[n] for n in range(1, max_n + 1)]

    w_conv = [0] * (max_n + 1)
    for m in range(1, max_n + 1):
        acc = 0
        for j in range(1, m + 1):
            acc += math.comb(m, j) * r2c[j] * r2c[m - j]
        w_conv[m] = acc

    unique_broker = []
    for n in range(1, max_n + 1):
        acc = 0
        for s in range(1, n):
            acc += math.comb(n, s) * (s * b_block[s + 1]) * w_conv[n - s]
        unique_broker.append(acc)

    p_critsep = []
    a_critpairs = []
    b_singlebroker = []
    for n in range(1, max_n + 1):
        sep = 0
        for k in range(1, n):
            sep += math.comb(n - 2, k - 1) * ((1 << k) - 1) * c[k] * c[n - k + 1]
        p_critsep.append(sep)
        a_critpairs.append(n * (n - 1) * sep)
        b_singlebroker.append(c[n + 1] - ((1 << n) - 1) * c[n])

    return {
        "blocks_b2": b_block[2:],
        "P_CritSep": p_critsep,
        "A_CritPairs": a_critpairs,
        "A_EPI4NW": epi,
        "A_Root2Conn": r2c[1:],
        "A_UniqueBroker": unique_broker,
        "B_SingleBroker": b_singlebroker,
    }


def _poly_mul(a: List[Fraction], b: List[Fraction], deg: int) -> List[Fraction]:
    out = [Fraction(0)] * (deg + 1)
    for i in range(min(len(a), deg + 1)):
        if a[i] == 0:
            continue
        for j in range(min(len(b), deg + 1 - i)):
            out[i + j] += a[i] * b[j]
    return out


def _poly_exp(f: List[Fraction], deg: int) -> List[Fraction]:
    assert f[0] == 0
    e = [Fraction(0)] * (deg + 1)
    e[0] = Fraction(1)
    for n in range(1, deg + 1):
        s = sum((k * f[k] * e[n - k] for k in range(1, min(n + 1, len(f)))), Fraction(0))
        e[n] = s / n
    return e


def _poly_log(e: List[Fraction], deg: int) -> List[Fraction]:
    assert e[0] == 1
    l_ser = [Fraction(0)] * (deg + 1)
    for n in range(1, deg + 1):
        s = n * e[n] - sum((k * l_ser[k] * e[n - k] for k in range(1, n)), Fraction(0))
        l_ser[n] = s / n
    return l_ser


def _poly_comp(g: List[Fraction], h: List[Fraction], deg: int) -> List[Fraction]:
    assert h[0] == 0
    out = [Fraction(0)] * (deg + 1)
    hk = [Fraction(0)] * (deg + 1)
    hk[0] = Fraction(1)
    for k in range(min(len(g), deg + 1)):
        if g[k] != 0:
            for i in range(deg + 1):
                out[i] += g[k] * hk[i]
        if k < deg:
            hk = _poly_mul(hk, h, deg)
    return out


def _poly_revert(y_ser: List[Fraction], deg: int) -> List[Fraction]:
    assert y_ser[0] == 0 and y_ser[1] == 1
    x_ser = [Fraction(0)] * (deg + 1)
    x_ser[1] = Fraction(1)
    for n in range(2, deg + 1):
        x_ser[n] = -_poly_comp(y_ser, x_ser, n)[n]
    return x_ser


def engine_c_rational_egf_inversion(max_n: int) -> Dict[str, List[int]]:
    """Engine C: Exact rational formal power series Riddell-Harary block-cut inversion."""
    c = connected_labeled_graphs(max_n + 1)
    c_prime = [Fraction(c[n + 1], math.factorial(n)) for n in range(max_n + 1)]
    y_pointed = [Fraction(0)] + c_prime[:max_n]
    x_inv = _poly_revert(y_pointed, max_n)
    b_prime = _poly_comp(_poly_log(c_prime, max_n), x_inv, max_n)

    exp_b_prime = _poly_exp(b_prime, max_n)
    r2c = [int(exp_b_prime[n] * math.factorial(n)) for n in range(1, max_n + 1)]
    epi = [c[n + 1] - r2c[n - 1] for n in range(1, max_n + 1)]

    x_b_second = [Fraction(s) * b_prime[s] for s in range(max_n + 1)]
    exp_minus_one = [Fraction(0)] + exp_b_prime[1:]
    u1_egf = _poly_mul(x_b_second, _poly_mul(exp_b_prime, exp_minus_one, max_n), max_n)
    unique_broker = [int(u1_egf[n] * math.factorial(n)) for n in range(1, max_n + 1)]

    left_egf = [
        Fraction(((1 << (j + 1)) - 1) * c[j + 1], math.factorial(j))
        for j in range(max_n)
    ]
    right_egf = [
        Fraction(c[j + 2], math.factorial(j))
        for j in range(max_n)
    ]
    p_prod = _poly_mul(left_egf, right_egf, max_n)
    p_critsep = [0] + [
        int(p_prod[n - 2] * math.factorial(n - 2)) for n in range(2, max_n + 1)
    ]
    a_critpairs = [n * (n - 1) * p_critsep[n - 1] for n in range(1, max_n + 1)]
    b_singlebroker = [c[n + 1] - ((1 << n) - 1) * c[n] for n in range(1, max_n + 1)]

    return {
        "P_CritSep": p_critsep,
        "A_CritPairs": a_critpairs,
        "A_EPI4NW": epi,
        "A_Root2Conn": r2c,
        "A_UniqueBroker": unique_broker,
        "B_SingleBroker": b_singlebroker,
    }


def format_bfile(terms: List[int], offset: int = 1) -> str:
    lines = [f"{offset + idx} {val}" for idx, val in enumerate(terms)]
    return "\n".join(lines) + "\n"


class TestEpi4nwD87f03CarbonReferee(unittest.TestCase):
    def test_01_three_engine_agreement_n1_to_5(self) -> None:
        dp = engine_b_pure_integer_dp(10)
        egf = engine_c_rational_egf_inversion(10)
        for n in range(1, 6):
            bf = engine_a_bitmask_bruteforce(n)
            for key in ("P_CritSep", "A_CritPairs", "A_EPI4NW", "A_Root2Conn", "A_UniqueBroker", "B_SingleBroker"):
                self.assertEqual(bf[key], dp[key][n - 1], f"BF vs DP mismatch on {key} at n={n}")
                self.assertEqual(bf[key], egf[key][n - 1], f"BF vs EGF mismatch on {key} at n={n}")

    def test_02_dp_vs_egf_agreement_n1_to_20(self) -> None:
        dp = engine_b_pure_integer_dp(20)
        egf = engine_c_rational_egf_inversion(20)
        for key in ("P_CritSep", "A_CritPairs", "A_EPI4NW", "A_Root2Conn", "A_UniqueBroker", "B_SingleBroker"):
            self.assertEqual(dp[key], egf[key], f"DP vs EGF mismatch on {key}")

    def test_03_claimed_oeis_04904_d87f03_3_epi4nw(self) -> None:
        dp = engine_b_pure_integer_dp(10)
        self.assertEqual(dp["A_EPI4NW"][:8], CLAIMED_A_EPI4NW_1_8)

    def test_04_claimed_siblings_1_2_4(self) -> None:
        dp = engine_b_pure_integer_dp(10)
        self.assertEqual(dp["P_CritSep"][:10], CLAIMED_P_CRITSEP_1_10)
        self.assertEqual(dp["A_CritPairs"][:10], CLAIMED_A_CRITPAIRS_1_10)
        self.assertEqual(dp["A_Root2Conn"][:8], CLAIMED_A_ROOT2CONN_1_8)

    def test_05_partition_and_symmetry_identities(self) -> None:
        c = connected_labeled_graphs(21)
        dp = engine_b_pure_integer_dp(20)
        for n in range(1, 21):
            self.assertEqual(dp["A_EPI4NW"][n - 1] + dp["A_Root2Conn"][n - 1], c[n + 1])
            self.assertEqual(dp["A_CritPairs"][n - 1], n * (n - 1) * dp["P_CritSep"][n - 1])
            self.assertLessEqual(dp["A_UniqueBroker"][n - 1], dp["A_EPI4NW"][n - 1])

    def test_06_phase_transitions_and_asymptotic_laws(self) -> None:
        c = connected_labeled_graphs(21)
        dp = engine_b_pure_integer_dp(20)
        ratios = [Fraction(dp["A_EPI4NW"][n - 1], c[n + 1]) for n in range(1, 16)]
        self.assertEqual(ratios[2], Fraction(12, 19))
        for idx, r in enumerate(ratios):
            if idx != 2:
                self.assertLess(r, ratios[2])
        majority_ns = [n for n in range(1, 16) if dp["A_EPI4NW"][n - 1] > dp["A_Root2Conn"][n - 1]]
        self.assertEqual(majority_ns, [3, 4, 5])
        cond_u1 = [Fraction(dp["A_UniqueBroker"][n - 1], dp["A_EPI4NW"][n - 1]) for n in range(2, 20)]
        self.assertEqual(cond_u1[3], Fraction(215, 348))
        self.assertEqual(min(cond_u1), Fraction(215, 348))
        self.assertGreater(float(cond_u1[-1]), 0.999)
        pair_ratio_20 = dp["A_CritPairs"][19] / dp["A_EPI4NW"][19]
        self.assertAlmostEqual(pair_ratio_20, 2.0 * 19.0 / 20.0, delta=0.002)


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestEpi4nwD87f03CarbonReferee)
    res = unittest.TextTestRunner(verbosity=2).run(suite)
    if not res.wasSuccessful():
        raise SystemExit(1)
    dp25 = engine_b_pure_integer_dp(25)
    self_bytes = pathlib.Path(__file__).read_bytes()
    summary = {
        "kod_sha256": hashlib.sha256(self_bytes).hexdigest(),
        "kod_bayt": len(self_bytes),
        "A_EPI4NW_1_8": dp25["A_EPI4NW"][:8],
        "A_EPI4NW_1_15": dp25["A_EPI4NW"][:15],
        "A_Root2Conn_1_8": dp25["A_Root2Conn"][:8],
        "P_CritSep_1_10": dp25["P_CritSep"][:10],
        "A_CritPairs_1_10": dp25["A_CritPairs"][:10],
        "A_UniqueBroker_1_12": dp25["A_UniqueBroker"][:12],
        "B_SingleBroker_1_12": dp25["B_SingleBroker"][:12],
        "bfile_25_sha256": hashlib.sha256(format_bfile(dp25["A_EPI4NW"][:25], 1).encode("utf-8")).hexdigest(),
    }
    print(json.dumps(summary, indent=2))
