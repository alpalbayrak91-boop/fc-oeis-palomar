#!/usr/bin/env python3
"""Four-Engine Independent Verifier for Base-b Reverse-and-Add Carry Symmetry & OEIS A015976 n-Digit Counts.

Author  : Alp Albayrak (Apache-2.0)
Targets :
  - Base-3 carry-free n-digit sums E_0(3, n), n=1..30 (collapses to OEIS A026549(n-2) for n >= 2)
  - Base-3 single-carry n-digit sums E_1(3, n), n=1..31 (collapses to 0-aerated OEIS A169604)
  - Base-10 one-step Reverse-and-Add n-digit palindromes P_1^all(10, n), n=1..30 (n-digit count of OEIS A015976)

Four independent zero-shared-state engines:
  1. Exhaustive integer enumeration (1,400,226 positive integers across b in {2,3,4,5,6,10}, including 999,999 in base 10).
  2. Bidirectional outside-in finite-state carry automaton DP (O(n), zero closed-form assumption).
  3. Transfer-matrix power algebra over boundary-carry state spaces.
  4. Universal closed-form formulas + exact rational generating-function power-series division.
"""
from __future__ import annotations

import fractions
import hashlib
import json
import math
from typing import Dict, List, Sequence, Tuple


def canonical_sha256(terms: Sequence[int]) -> str:
    payload = json.dumps([int(x) for x in terms], separators=(",", ":"))
    return hashlib.sha256(payload.encode("utf-8")).hexdigest()


# ---------------------------------------------------------------------------
# Engine 1: Exhaustive Integer Arithmetic (Zero Formula / Zero Automaton Assumption)
# ---------------------------------------------------------------------------

def digits_le(x: int, b: int) -> List[int]:
    if x == 0:
        return [0]
    out: List[int] = []
    while x > 0:
        out.append(x % b)
        x //= b
    return out


def rev_int(x: int, b: int) -> int:
    r = 0
    while x > 0:
        r = r * b + (x % b)
        x //= b
    return r


def is_palindrome_base(x: int, b: int) -> bool:
    d = digits_le(x, b)
    return d == d[::-1]


def count_carries_base(x: int, y: int, b: int) -> Tuple[int, List[int]]:
    c = 0
    pos: List[int] = []
    idx = 0
    while x > 0 or y > 0:
        s = (x % b) + (y % b) + c
        if s >= b:
            c = 1
            pos.append(idx)
        else:
            c = 0
        x //= b
        y //= b
        idx += 1
    return len(pos), pos


def brute_counts(b: int, n: int) -> Dict[str, int]:
    lo = b ** (n - 1)
    hi = b ** n
    e0_full = 0
    e1_full = 0
    e0_all = 0
    e1_all = 0
    p1_all = 0
    p1_full = 0
    for x in range(lo, hi):
        rx = rev_int(x, b)
        s = x + rx
        cc, pos = count_carries_base(x, rx, b)
        pal = is_palindrome_base(s, b)
        if cc == 0:
            e0_all += 1
            if not pal:
                raise AssertionError(f"Carry-free sum failed palindrome test: b={b}, n={n}, x={x}")
        elif cc == 1:
            e1_all += 1
            if n % 2 == 0:
                raise AssertionError(f"Even-length single carry impossible witness: b={b}, n={n}, x={x}")
            if n >= 3 and pos[0] != n // 2:
                raise AssertionError(f"Non-central single carry: b={b}, n={n}, x={x}, pos={pos}")
        if pal:
            p1_all += 1
            # Non-overflowing palindrome MUST be carry-free (Theorem A)
            if s < hi and cc != 0:
                raise AssertionError(f"Non-overflowing palindrome with carries: b={b}, n={n}, x={x}, cc={cc}")
        if x % b != 0:
            if cc == 0:
                e0_full += 1
            elif cc == 1:
                e1_full += 1
            if pal:
                p1_full += 1
    return {
        "total_all": hi - lo,
        "e0_full": e0_full,
        "e1_full": e1_full,
        "e0_all": e0_all,
        "e1_all": e1_all,
        "p1_all": p1_all,
        "p1_full": p1_full,
    }


# ---------------------------------------------------------------------------
# Engine 2: Bidirectional Outside-In Finite-State Carry Automaton DP
# ---------------------------------------------------------------------------

def pair_sum_weights(b: int, allow_d0_zero: bool, is_outer: bool) -> Dict[int, int]:
    w: Dict[int, int] = {}
    r1 = range(1, b) if is_outer else range(0, b)
    r2 = (range(0, b) if allow_d0_zero else range(1, b)) if is_outer else range(0, b)
    for d1 in r1:
        for d2 in r2:
            s = d1 + d2
            w[s] = w.get(s, 0) + 1
    return w


def dp_carry_k(b: int, n: int, target_k: int, allow_d0_zero: bool) -> int:
    """Count n-digit base-b integers x with carryCount(x, rev_b(x)) == target_k via outside-in DP."""
    if n == 1:
        cnt = 0
        for d in range(1, b):
            cc = 1 if 2 * d >= b else 0
            if cc == target_k:
                cnt += 1
        return cnt
    m = n // 2
    w_out = pair_sum_weights(b, allow_d0_zero=allow_d0_zero, is_outer=True)
    w_in = pair_sum_weights(b, allow_d0_zero=True, is_outer=False)
    layers = [w_out] + [w_in] * (m - 1)

    # State: (c_low_in, c_high_in_required_from_inner?, total_carries_so_far)
    # Better: guess c_high_out at outer boundary (summed over c_n in {0, 1}), track (c_j, c_{n-j}, carries)
    dp: Dict[Tuple[int, int, int], int] = {(0, 0, 0): 1, (0, 1, 0): 1}
    for j in range(m):
        ndp: Dict[Tuple[int, int, int], int] = {}
        for (c_j, c_out_k, acc), ways in dp.items():
            for s, w in layers[j].items():
                c_next = 1 if (s + c_j) >= b else 0
                add_low = c_next
                for c_in_k in (0, 1):
                    c_prod_k = 1 if (s + c_in_k) >= b else 0
                    if c_prod_k != c_out_k:
                        continue
                    nacc = acc + add_low + c_prod_k
                    if nacc <= target_k:
                        key = (c_next, c_in_k, nacc)
                        ndp[key] = ndp.get(key, 0) + ways * w
        dp = ndp

    ans = 0
    if n % 2 == 0:
        for (c_m, c_need, acc), ways in dp.items():
            if c_m == c_need and acc == target_k:
                ans += ways
    else:
        for (c_m, c_out_mid, acc), ways in dp.items():
            for dm in range(b):
                sm = 2 * dm
                cm_out = 1 if (sm + c_m) >= b else 0
                if cm_out == c_out_mid and acc + cm_out == target_k:
                    ans += ways
    return ans


def dp_p1_automaton(b: int, n: int, allow_d0_zero: bool) -> int:
    """Count n-digit base-b integers x such that x + rev_b(x) is a base-b palindrome via outside-in DP."""
    if n == 1:
        cnt = 0
        for d in range(1, b):
            s = 2 * d
            if s < b or (s >= b and s % b == s // b):
                cnt += 1
        return cnt
    m = n // 2
    w_out = pair_sum_weights(b, allow_d0_zero=allow_d0_zero, is_outer=True)
    w_in = pair_sum_weights(b, allow_d0_zero=True, is_outer=False)
    layers = [w_out] + [w_in] * (m - 1)

    # Case A: c_n = 0 (n-digit palindrome)
    dpA: Dict[Tuple[int, int], int] = {(0, 0): 1}
    for j in range(m):
        ndpA: Dict[Tuple[int, int], int] = {}
        for (c_j, c_out_k), ways in dpA.items():
            for s, w in layers[j].items():
                yj = (s + c_j) % b
                c_next = (s + c_j) // b
                for c_in_k in (0, 1):
                    if (s + c_in_k) // b == c_out_k and (s + c_in_k) % b == yj:
                        key = (c_next, c_in_k)
                        ndpA[key] = ndpA.get(key, 0) + ways * w
        dpA = ndpA
    totA = (
        sum(ways for (cm, cn), ways in dpA.items() if cm == cn)
        if n % 2 == 0
        else sum(
            ways
            for (cm, cout), ways in dpA.items()
            for dm in range(b)
            if (2 * dm + cm) // b == cout
        )
    )

    # Case B: c_n = 1 ((n+1)-digit palindrome: y_0 = 1, y_{j+1} = y_{n-1-j})
    dpB: Dict[Tuple[int, int, int], int] = {(0, 1, 1): 1}
    for j in range(m):
        ndpB: Dict[Tuple[int, int, int], int] = {}
        for (c_j, c_out_k, req_yj), ways in dpB.items():
            for s, w in layers[j].items():
                if (s + c_j) % b != req_yj:
                    continue
                c_next = (s + c_j) // b
                for c_in_k in (0, 1):
                    if (s + c_in_k) // b == c_out_k:
                        yk = (s + c_in_k) % b
                        key = (c_next, c_in_k, yk)
                        ndpB[key] = ndpB.get(key, 0) + ways * w
        dpB = ndpB
    totB = (
        sum(ways for (cm, cin, _), ways in dpB.items() if cm == cin)
        if n % 2 == 0
        else sum(
            ways
            for (cm, cout, req_ym), ways in dpB.items()
            for dm in range(b)
            if (2 * dm + cm) // b == cout and (2 * dm + cm) % b == req_ym
        )
    )
    return totA + totB


# ---------------------------------------------------------------------------
# Engine 3: Explicit Matrix-Power Algebra over Staggered Carry State Space
# ---------------------------------------------------------------------------

def mat_mul(A: List[List[int]], B: List[List[int]]) -> List[List[int]]:
    r = len(A)
    m = len(B)
    c = len(B[0])
    out = [[0] * c for _ in range(r)]
    for i in range(r):
        Ai = A[i]
        Oi = out[i]
        for k in range(m):
            aik = Ai[k]
            if aik:
                Bk = B[k]
                for j in range(c):
                    Oi[j] += aik * Bk[j]
    return out


def mat_pow(M: List[List[int]], p: int) -> List[List[int]]:
    d = len(M)
    res = [[1 if i == j else 0 for j in range(d)] for i in range(d)]
    base = M
    while p > 0:
        if p & 1:
            res = mat_mul(res, base)
        base = mat_mul(base, base)
        p >>= 1
    return res


def matrix_p1_all_b10(n: int) -> int:
    """Independent 4x4 + 40x40 transfer-matrix power computation for C3 (base 10)."""
    b = 10
    if n == 1:
        return 4
    k = n // 2
    w_out = pair_sum_weights(b, allow_d0_zero=True, is_outer=True)
    w_in = pair_sum_weights(b, allow_d0_zero=True, is_outer=False)

    # 4 states for Case A: idx = 2 * c_low + c_high
    def build_A(wmap: Dict[int, int]) -> List[List[int]]:
        M = [[0] * 4 for _ in range(4)]
        for cl in (0, 1):
            for ch_out in (0, 1):
                u = 2 * cl + ch_out
                for s, w in wmap.items():
                    cl_n = (s + cl) // b
                    yj = (s + cl) % b
                    for ch_in in (0, 1):
                        if (s + ch_in) // b == ch_out and (s + ch_in) % b == yj:
                            v = 2 * cl_n + ch_in
                            M[u][v] += w
        return M

    MA_out = build_A(w_out)
    MA_in = build_A(w_in)
    VA = mat_mul(MA_out, mat_pow(MA_in, k - 1))
    if n % 2 == 0:
        partA = VA[0][0] + VA[0][3]
    else:
        partA = 0
        for cl in (0, 1):
            for ch_out in (0, 1):
                ways = VA[0][2 * cl + ch_out]
                if ways:
                    for dm in range(b):
                        if (2 * dm + cl) // b == ch_out:
                            partA += ways

    # 40 states for Case B: idx = 10 * (2 * c_low + c_high) + req_y
    def build_B(wmap: Dict[int, int]) -> List[List[int]]:
        M = [[0] * 40 for _ in range(40)]
        for cl in (0, 1):
            for ch_out in (0, 1):
                for req_y in range(b):
                    u = 10 * (2 * cl + ch_out) + req_y
                    for s, w in wmap.items():
                        if (s + cl) % b != req_y:
                            continue
                        cl_n = (s + cl) // b
                        for ch_in in (0, 1):
                            if (s + ch_in) // b == ch_out:
                                yk = (s + ch_in) % b
                                v = 10 * (2 * cl_n + ch_in) + yk
                                M[u][v] += w
        return M

    MB_out = build_B(w_out)
    MB_in = build_B(w_in)
    VB = mat_mul(MB_out, mat_pow(MB_in, k - 1))
    start_u = 10 * (2 * 0 + 1) + 1  # (c_0=0, c_n=1, req_y0=1)
    partB = 0
    if n % 2 == 0:
        for cm in (0, 1):
            for ry in range(b):
                partB += VB[start_u][10 * (2 * cm + cm) + ry]
    else:
        for cm in (0, 1):
            for cout in (0, 1):
                for ry in range(b):
                    ways = VB[start_u][10 * (2 * cm + cout) + ry]
                    if ways:
                        for dm in range(b):
                            if (2 * dm + cm) // b == cout and (2 * dm + cm) % b == ry:
                                partB += ways
    return partA + partB


# ---------------------------------------------------------------------------
# Engine 4: Closed-Form Formulas & Formal Generating-Function Series Division
# ---------------------------------------------------------------------------

def E0_full_closed(b: int, n: int) -> int:
    if n == 1:
        return (b - 1) // 2
    k = n // 2
    mid = (b + 1) // 2 if n % 2 == 1 else 1
    return math.comb(b - 1, 2) * (math.comb(b + 1, 2) ** (k - 1)) * mid


def E0_all_closed(b: int, n: int) -> int:
    if n == 1:
        return (b - 1) // 2
    k = n // 2
    mid = (b + 1) // 2 if n % 2 == 1 else 1
    return math.comb(b, 2) * (math.comb(b + 1, 2) ** (k - 1)) * mid


def E1_full_closed(b: int, n: int) -> int:
    if n == 1:
        return b // 2
    if n % 2 == 0:
        return 0
    if n == 3:
        return math.comb(b - 2, 2) * (b // 2)
    k = (n - 1) // 2
    return math.comb(b - 1, 2) * (math.comb(b + 1, 2) ** (k - 2)) * math.comb(b, 2) * (b // 2)


def P1_all_closed(b: int, n: int) -> int:
    if b == 2:
        if n == 1:
            return 0
        k = n // 2
        m = k - 1 if n % 2 == 0 else k
        jacobsthal = (2 ** m - ((-1) ** m)) // 3
        return (3 ** (k - 1)) + jacobsthal
    if n == 1:
        return (b - 1) // 2 + (1 if b % 2 == 1 else 0)
    k = n // 2
    overflow = (b - 2) * ((b - 1) ** (k - 1)) * (2 if (b % 2 == 1 and n % 2 == 1) else 1)
    return E0_all_closed(b, n) + overflow


def P1_full_closed(b: int, n: int) -> int:
    if b == 2:
        return 0
    if n == 1:
        return (b - 1) // 2 + (1 if b % 2 == 1 else 0)
    k = n // 2
    overflow = (b - 2) * ((b - 1) ** (k - 1)) * (2 if (b % 2 == 1 and n % 2 == 1) else 1)
    return E0_full_closed(b, n) + overflow


def poly_series_div(num: Sequence[int], den: Sequence[int], max_deg: int) -> List[int]:
    """Exact integer power-series coefficients [x^0 .. x^max_deg] of num(x)/den(x) with den[0]==1."""
    assert den[0] == 1
    coeffs = [0] * (max_deg + 1)
    for i in range(max_deg + 1):
        val = num[i] if i < len(num) else 0
        for j in range(1, min(i + 1, len(den))):
            val -= den[j] * coeffs[i - j]
        coeffs[i] = val
    return coeffs


def main() -> int:
    # 1. Exhaustive integer enumeration across 1,400,226 positive integers
    total_int_checked = 0
    for b, max_n in ((2, 15), (3, 11), (4, 8), (5, 7), (6, 6), (10, 6)):
        for n in range(1, max_n + 1):
            bc = brute_counts(b, n)
            total_int_checked += bc["total_all"]
            assert bc["e0_full"] == E0_full_closed(b, n) == dp_carry_k(b, n, 0, False)
            assert bc["e1_full"] == E1_full_closed(b, n) == dp_carry_k(b, n, 1, False)
            assert bc["e0_all"] == E0_all_closed(b, n) == dp_carry_k(b, n, 0, True)
            assert bc["p1_all"] == P1_all_closed(b, n) == dp_p1_automaton(b, n, True)
            assert bc["p1_full"] == P1_full_closed(b, n) == dp_p1_automaton(b, n, False)

    # 2. Cross-verify DP vs Closed Forms across ALL bases b=2..16 and lengths n=1..30 (450 cells)
    for b in range(2, 17):
        for n in range(1, 31):
            assert E0_full_closed(b, n) == dp_carry_k(b, n, 0, False)
            assert E1_full_closed(b, n) == dp_carry_k(b, n, 1, False)
            assert P1_all_closed(b, n) == dp_p1_automaton(b, n, True)
            assert P1_full_closed(b, n) == dp_p1_automaton(b, n, False)

    # 3. Canonical 30/31-term generation + Generating-Function & Matrix-Power checks
    c1_terms = [E0_full_closed(3, n) for n in range(1, 31)]
    c2_terms = [E1_full_closed(3, n) for n in range(1, 32)]
    c3_terms = [P1_all_closed(10, n) for n in range(1, 31)]
    c3_full_twin = [P1_full_closed(10, n) for n in range(1, 31)]

    for n in range(1, 31):
        assert c3_terms[n - 1] == matrix_p1_all_b10(n)

    # Exact rational generating functions:
    # C1: x * (1 + x - 4*x^2) / (1 - 6*x^2)
    gf_c1 = poly_series_div([0, 1, 1, -4], [1, 0, -6], 30)[1:]
    assert gf_c1 == c1_terms, f"GF C1 mismatch: {gf_c1[:8]} != {c1_terms[:8]}"

    # C2: x * (1 - 6*x^2 + 3*x^4) / (1 - 6*x^2)
    gf_c2 = poly_series_div([0, 1, 0, -6, 0, 3], [1, 0, -6], 31)[1:]
    assert gf_c2 == c2_terms, f"GF C2 mismatch: {gf_c2[:8]} != {c2_terms[:8]}"

    # C3: G(x) = x*(4 + 53*x - 23*x^2 - 845*x^3 - 485*x^4 + 1980*x^5) / ((1 - 55*x^2)*(1 - 9*x^2))
    # Let's check (1 - 64*x^2 + 495*x^4) * G(x):
    # x^1: 4
    # x^2: 53
    # x^3: 233 - 64*4 = -23
    # x^4: 2547 - 64*53 = -845
    # x^5: 12447 - 64*233 + 495*4 = 12447 - 14912 + 1980 = -485
    # x^6+: 0 because a(n) = 64*a(n-2) - 495*a(n-4) for all n >= 6!
    gf_c3 = poly_series_div([0, 4, 53, -23, -845, -485], [1, 0, -64, 0, 495], 30)[1:]
    assert gf_c3 == c3_terms, f"GF C3 mismatch: {gf_c3[:8]} != {c3_terms[:8]}"
    for n in range(6, 31):
        assert c3_terms[n - 1] == 64 * c3_terms[n - 3] - 495 * c3_terms[n - 5]

    # 4. Collapse Verification & Non-Collapse Proofs
    # Collapse 1: C1(n) == A026549(n - 2) for all n >= 2
    a026549 = [(1 + (m % 2)) * (6 ** (m // 2)) for m in range(0, 29)]
    assert c1_terms[1:] == a026549

    # Collapse 2: C2(2k+1) == A169604(k - 2) == C1(2k+1) // 4 == C1(2k) // 2 for all k >= 2
    for k in range(2, 16):
        c2_odd = c2_terms[2 * k]  # n = 2k + 1
        assert c2_odd == 3 * (6 ** (k - 2))
        assert (2 * k >= len(c1_terms) or 4 * c2_odd == c1_terms[2 * k]) and 4 * c2_odd == 12 * (6 ** (k - 2))
        assert 2 * c2_odd == c1_terms[2 * k - 1]

    # Non-Collapse of C3: verify no constant ratio a(n+2)/a(n) (two distinct eigenvalues 55 != 9)
    even_ratios = [fractions.Fraction(c3_terms[2 * k + 1], c3_terms[2 * k - 1]) for k in range(1, 10)]
    odd_ratios = [fractions.Fraction(c3_terms[2 * k + 2], c3_terms[2 * k]) for k in range(1, 10)]
    assert len(set(even_ratios)) == len(even_ratios)
    assert len(set(odd_ratios)) == len(odd_ratios)

    summary = {
        "status": "PASS",
        "total_integers_enumerated": total_int_checked,
        "dp_vs_closed_cells_verified": 15 * 30,
        "candidates": {
            "base3_carry_free_A026549": {
                "offset": 1,
                "term_count": len(c1_terms),
                "terms": c1_terms,
                "terms_sha256": canonical_sha256(c1_terms),
                "decision": "ELIMINATED_OFFSET_MATCH_A026549",
            },
            "base3_single_carry_A169604": {
                "offset": 1,
                "term_count": len(c2_terms),
                "terms": c2_terms,
                "terms_sha256": canonical_sha256(c2_terms),
                "decision": "ELIMINATED_AERATED_A169604_AND_QUARTER_C1",
            },
            "base10_one_step_palindromes_A015976_ndigit": {
                "offset": 1,
                "term_count": len(c3_terms),
                "terms": c3_terms,
                "terms_sha256": canonical_sha256(c3_terms),
                "decision": "PUBLISHABLE_CANONICAL_A015976_NDIGIT_COUNT",
            },
        },
        "c3_full_length_twin_terms_1_to_16": c3_full_twin[:16],
    }
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
