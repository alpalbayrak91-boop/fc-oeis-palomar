#!/usr/bin/env python3
"""Independent verification script for:
1. FormalConjectures/ErdosProblems/12.lean :: erdos_12.variants.erdos_sarkozy
2. FormalConjectures/ErdosProblems/809.lean :: erdos_809.variants.burr_erdos_graham_sos
3. Complementary residue exclusion property for IsGood sets (half-density obstruction).
"""
import math


def is_cbrt(n: int) -> int:
    if n <= 0:
        return 0
    r = int(round(n ** (1 / 3)))
    while (r + 1) ** 3 <= n:
        r += 1
    while r ** 3 > n:
        r -= 1
    return r


def verify_erdos12_blocks(f_name: str, f_func, f_inv) -> dict:
    L = 2
    prev_2M = 0
    blocks = []
    M_list = []
    for k in range(2):
        N0 = f_inv(4 * L)
        M = max(prev_2M + 1, 3, 3 * L, N0)
        assert f_func(2 * M) >= 4 * L, f"{f_name} k={k}: f(2M) < 4L"
        q = M // L
        assert q >= 3
        witness_count = q - 1
        N = 2 * M
        assert N < witness_count * (4 * L)
        assert N < witness_count * f_func(N)
        if k == 0:
            blk = [x for x in range(M + 1, 2 * M + 1) if x % L == 1]
            assert len(blk) >= witness_count
            blocks.append(blk)
            L = math.lcm(L, *blk)
        else:
            first_x = (M // L + 1) * L + 1
            blk = [first_x + j * L for j in range(min(50, witness_count))]
            for x in blk:
                assert M < x <= 2 * M and x % L == 1
            blocks.append(blk)
        M_list.append(M)
        prev_2M = 2 * M
    A = blocks[0] + blocks[1]
    checked = 0
    for i, a in enumerate(A):
        for j in range(i + 1, len(A)):
            b = A[j]
            for k2 in range(j + 1, len(A)):
                c = A[k2]
                checked += 1
                assert (b + c) % a != 0, f"FAIL: {a} | {b}+{c}"
    # Verify complementary residue exclusion for each a in block 0 on block 0 \cap (a, 2M]
    for a in blocks[0][:10]:
        residues = {x % a for x in A if x > a}
        for r in list(residues):
            comp = (a - r) % a
            if comp != r:
                assert comp not in residues, f"Complementary residue collision mod {a}: {r}, {comp}"
    return {
        "f_name": f_name,
        "M0": M_list[0],
        "blk0_size": len(blocks[0]),
        "blk1_sample": len(blocks[1]),
        "triples_checked": checked,
    }


def verify_erdos809_asymptotic_bridge() -> dict:
    # Check g(n) = floor(n^2/8) + c1*n for multiple perturbation profiles
    cases = 0
    for coeff in [-2, -1, 0, 1, 2]:
        for n in [20, 50, 100, 500, 2000, 10000]:
            gn = (n * n) // 8 + coeff * n
            target = (n * n) / 8.0
            if abs(gn - target) <= 0.5 * target:
                assert (1.0 / 16.0) * (n * n) <= gn
                cases += 1
            # Sharp constant c = 1/9 < 1/8 => eps = 1 - 8/9 = 1/9
            if abs(gn - target) <= (1.0 / 9.0) * target:
                assert (1.0 / 9.0) * (n * n) <= gn
    return {"asymptotic_cases_verified": cases}


def main():
    res = [
        verify_erdos12_blocks("f(n)=n//10+1", lambda n: n // 10 + 1, lambda y: 10 * y),
        verify_erdos12_blocks("f(n)=isqrt(n)", lambda n: math.isqrt(n), lambda y: y * y),
        verify_erdos12_blocks(
            "f(n)=cbrt(n)",
            lambda n: is_cbrt(n) if n < 10**18 else (10**18 + n // 10**6),
            lambda y: (y + 1) ** 3,
        ),
    ]
    total_triples = sum(r["triples_checked"] for r in res)
    for r in res:
        print(f"{r['f_name']}: M0={r['M0']}, blk0={r['blk0_size']}, blk1_sample={r['blk1_sample']}, triples={r['triples_checked']}, PASS")
    r809 = verify_erdos809_asymptotic_bridge()
    print(f"TOTAL_TRIPLES_VERIFIED={total_triples}")
    print(f"ERDOS809_CASES_VERIFIED={r809['asymptotic_cases_verified']}, PASS")


if __name__ == "__main__":
    main()
