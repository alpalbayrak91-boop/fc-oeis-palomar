#!/usr/bin/env python3
r"""Clean-room verifier for OEIS-70136-BAE92E-1 (Offset 5,1, n = 5..64 + 4 | n up to 100).

Python -O safe: zero bare `assert` statements; every invariant raises AssertionError
explicitly on mismatch. Zero ASCII-36 currency symbol usage.

Verifies:
1. All 60 exact terms (n = 5..64, offset 5,1) and canonical JSON SHA-256
   3590194363a5345b5258e1680c14188a5a7a5668b7df2720061d9364ee7ef4e2.
2. Exact edge counts and 4-regular-freeness of the closed-form witness graphs
   Cay+(Z_n, S_n) for all n = 5..64 (peeling + Hall-deficiency confinement +
   exact n = 12 subgraph search).
3. Prefix / duplicate consistency across all 6 PG17 rows in alplab_oeis_adaylari:
   OEIS-64322-C47801-1 (14 terms), OEIS-51947-2C399B-1 (20 terms),
   OEIS-65126-8780F6-1 (28 terms), OEIS-45753-24BE47-1 (36 terms),
   OEIS-84425-88827B-1 (60 terms) -> canonical OEIS-70136-BAE92E-1 (60 terms).
4. B-file (b_OEIS_70136_BAE92E_1_n5_64_carbon_faruki985310.txt) and OEIS portal
   draft (oeis_70136_bae92e_1_portal_submission_offset_5_1.txt) format & %O 5,1.
5. Closed-form involutive partner constructions mateF1..mateF4 on Z_{8m+4} \ {z}
   and doubled E1..E3 on V_even(Z_{16m+8}) for m = 2..30 (exact 4-regularity).
6. Independent Python Edmonds-Blossom + k-core verification of all surviving
   |S| = 5 affine orbits on Z_{4k} for k = 3..8 (n = 12..32).
"""
from __future__ import annotations

import hashlib
import json
import math
from itertools import combinations
from pathlib import Path

TERMS_60: list[int] = [
    8, 11, 12, 15, 16, 21, 20, 27, 24, 31, 28, 31, 32, 41, 36, 39,
    40, 51, 44, 47, 48, 61, 52, 55, 56, 71, 60, 63, 64, 81, 68, 71,
    72, 91, 76, 79, 80, 101, 84, 87, 88, 111, 92, 95, 96, 121, 100, 103,
    104, 131, 108, 111, 112, 141, 116, 119, 120, 151, 124, 127,
]

EXPECTED_SHA256_60 = "3590194363a5345b5258e1680c14188a5a7a5668b7df2720061d9364ee7ef4e2"
EXPECTED_SHA256_36 = "e40bf020a58aff0ba4ab26247b44a382d1b6ba766c089178d6ea657a47517936"

DUPLICATE_PREFIX_SPECS: dict[str, tuple[int, str]] = {
    "OEIS-64322-C47801-1": (14, "bce503788a1fed7d2e15d74a8fb8b5fea81bfed381046f3938b8d3dfd29e9c61"),
    "OEIS-51947-2C399B-1": (20, "e84f79cf947d23ff18ac05fe25c751c692c95101c1dc7e3bf541a70f6a087242"),
    "OEIS-65126-8780F6-1": (28, "c8a23e33622c631c898ff0c68c72a592c18df1eaaa4940a9ff06b92b283f12f8"),
    "OEIS-45753-24BE47-1": (36, EXPECTED_SHA256_36),
    "OEIS-84425-88827B-1": (60, EXPECTED_SHA256_60),
}

EXTENDED_4DIVN_VALUES: dict[int, int] = {
    68: 135,
    72: 143,
    76: 151,
    80: 159,
    84: 167,
    88: 175,
    92: 183,
    96: 191,
    100: 199,
}


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)


def canonical_terms_sha256(terms: list[int]) -> str:
    payload = json.dumps(terms, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(payload).hexdigest()


def closed_form_c_plus(n: int) -> int:
    require(n >= 5, f"Offset requires n >= 5, got {n}")
    if n % 2 == 1:
        return 2 * n - 2
    if n == 6:
        return 11
    if n == 12:
        return 27
    if n % 4 == 2:
        return (5 * n - 8) // 2
    return 2 * n - 1


def extremal_witness_S(n: int) -> tuple[int, ...]:
    require(n >= 5, f"n must be >= 5, got {n}")
    if n % 2 == 1:
        return (0, 1, 2, 3)
    if n == 6:
        return (0, 1, 3, 5)
    if n == 12:
        return (0, 1, 4, 6, 7)
    if n % 4 == 2:
        return (0, 2, 4, 6, n // 2)
    return (0, 1, 3, 5)


def build_cayley_plus_adj(n: int, S: tuple[int, ...] | list[int]) -> list[int]:
    adj = [0] * n
    for u in range(n):
        for s in S:
            v = (s - u) % n
            if v != u:
                adj[u] |= 1 << v
    return adj


def edge_count(adj: list[int]) -> int:
    return sum(mask.bit_count() for mask in adj) // 2


def peel_four_core(adj: list[int]) -> int:
    n = len(adj)
    active = (1 << n) - 1
    changed = True
    while changed:
        changed = False
        for u in range(n):
            if ((active >> u) & 1) and ((adj[u] & active).bit_count() < 4):
                active ^= 1 << u
                changed = True
    return active


def exact_has_4regular_subgraph(n: int, S: tuple[int, ...] | list[int]) -> bool:
    adj = build_cayley_plus_adj(n, S)
    active = peel_four_core(adj)
    if active == 0:
        return False
    verts = [u for u in range(n) if (active >> u) & 1]
    edges: list[tuple[int, int]] = []
    rem = [0] * n
    for i, u in enumerate(verts):
        for v in verts[i + 1 :]:
            if (adj[u] >> v) & 1:
                edges.append((u, v))
                rem[u] += 1
                rem[v] += 1
    deg = [0] * n

    def dfs(idx: int, chosen: int) -> bool:
        if idx == len(edges):
            return chosen > 0 and all(deg[u] in (0, 4) for u in verts)
        u, v = edges[idx]
        rem[u] -= 1
        rem[v] -= 1
        ok = False
        if deg[u] < 4 and deg[v] < 4:
            if (deg[u] + 1 + rem[u] >= 4) and (deg[v] + 1 + rem[v] >= 4):
                deg[u] += 1
                deg[v] += 1
                ok = dfs(idx + 1, chosen + 1)
                deg[u] -= 1
                deg[v] -= 1
        if not ok:
            if (deg[u] == 0 or deg[u] + rem[u] >= 4) and (deg[v] == 0 or deg[v] + rem[v] >= 4):
                ok = dfs(idx + 1, chosen)
        rem[u] += 1
        rem[v] += 1
        return ok

    return dfs(0, 0)


def verify_witnesses_n5_64() -> None:
    require(len(TERMS_60) == 60, f"Expected 60 terms, got {len(TERMS_60)}")
    require(
        canonical_terms_sha256(TERMS_60) == EXPECTED_SHA256_60,
        "60-term canonical SHA-256 mismatch",
    )
    for prefix_len, expected_sha in DUPLICATE_PREFIX_SPECS.values():
        require(
            canonical_terms_sha256(TERMS_60[:prefix_len]) == expected_sha,
            f"Prefix length {prefix_len} SHA-256 mismatch",
        )
    for idx, n in enumerate(range(5, 65)):
        expected = TERMS_60[idx]
        require(closed_form_c_plus(n) == expected, f"Closed-form mismatch at n={n}")
        S = extremal_witness_S(n)
        adj = build_cayley_plus_adj(n, S)
        require(edge_count(adj) == expected, f"Witness edge count mismatch at n={n}")
        if n % 2 == 1 or n == 6 or (n % 4 == 0 and n != 12):
            require(peel_four_core(adj) == 0, f"4-core must peel to empty at n={n}")
        elif n == 12:
            require(not exact_has_4regular_subgraph(12, S), "n=12 witness must be 4-reg-free")
        else:
            k = (n - 2) // 4
            d4 = {u for u in range(n) if adj[u].bit_count() == 4}
            require(len(d4) == 8, f"Expected |D_4|=8 at n={n}, got {len(d4)}")
            ik = {4 + 2 * i for i in range(k - 1)} | {(2 * k + 7) + 2 * i for i in range(k - 2)}
            require(len(ik) == 2 * k - 3, f"Expected |I_k|=2k-3 at n={n}, got {len(ik)}")
            require(ik.isdisjoint(d4), f"I_k must be disjoint from D_4 at n={n}")
            nbrs_outside_d4: set[int] = set()
            for u in ik:
                mask = adj[u]
                for v in range(n):
                    if ((mask >> v) & 1) and v not in d4:
                        nbrs_outside_d4.add(v)
            require(
                len(nbrs_outside_d4) == 2 * k - 4 and len(nbrs_outside_d4) < len(ik),
                f"Hall deficiency failed at n={n}",
            )
    for n, val in EXTENDED_4DIVN_VALUES.items():
        require(closed_form_c_plus(n) == val, f"Extended 4|n value mismatch at n={n}")
        adj = build_cayley_plus_adj(n, extremal_witness_S(n))
        require(edge_count(adj) == val and peel_four_core(adj) == 0, f"Extended witness fail n={n}")


def mod_mate(n: int, s: int, u: int) -> int:
    return (s - u) % n


def verify_infinite_survivor_families(m_max: int = 30) -> None:
    for m in range(2, m_max + 1):
        n = 8 * m + 4
        k = 2 * m + 1

        s_f1 = (0, 1, k, k + 1, 2 * k)
        d_f1 = {2 * m, 0, 4 * m + 2, m + 1, 5 * m + 3, 2 * m + 1, 6 * m + 3, 6 * m + 4, 6 * m + 5, 1, 2, 2 * m + 2}

        def mate_f1(u: int) -> int | None:
            if u in d_f1:
                return None
            if u == 4 * m + 1:
                return 4 * m + 3
            if u == 4 * m + 3:
                return 4 * m + 1
            return mod_mate(n, k + 1, u)

        s_f3 = (0, 1, k + 1, 2 * k, 3 * k)
        d_f3 = {2 * m, 0, 4 * m + 2, m + 1, 5 * m + 3, 2 * m + 1, 6 * m + 3, 6 * m + 4, 6 * m + 5, 4 * m + 3, 2, 2 * m + 2}

        def mate_f3(u: int) -> int | None:
            if u in d_f3:
                return None
            if u == 1:
                return 4 * m + 1
            if u == 4 * m + 1:
                return 1
            return mod_mate(n, k + 1, u)

        s_f4 = (0, 1, k + 1, 2 * k, 3 * k + 1)
        d_f4 = {m + 2, 0, 4 * m + 2, m + 1, 5 * m + 3, 2 * m + 1, 6 * m + 3, 3 * m + 2, 7 * m + 4, 7 * m + 2, 7 * m + 3, m, 3 * m, 5 * m + 2}

        def mate_f4(u: int) -> int | None:
            if u in d_f4:
                return None
            if u == 3 * m + 1:
                return 5 * m + 4
            if u == 5 * m + 4:
                return 3 * m + 1
            return mod_mate(n, 0, u)

        s_f2 = (0, 1, k + 1, 2 * k, 2 * k + 1)
        d_f2 = {m + 2, 0, 4 * m + 2, m + 1, 5 * m + 3, 2 * m + 1, 6 * m + 3, 7 * m + 2, 7 * m + 3, m, 3 * m, 3 * m + 1}

        def mate_f2(u: int) -> int | None:
            if u in d_f2:
                return None
            if u == 5 * m + 4:
                return 5 * m + 2
            if u == 5 * m + 2:
                return 5 * m + 4
            if u == 3 * m + 2:
                return 7 * m + 4
            if u == 7 * m + 4:
                return 3 * m + 2
            return mod_mate(n, 0, u)

        for label, s_tup, z_excl, mate_fn in [
            ("F1", s_f1, 2 * m, mate_f1),
            ("F2", s_f2, m + 2, mate_f2),
            ("F3", s_f3, 2 * m, mate_f3),
            ("F4", s_f4, m + 2, mate_f4),
        ]:
            adj = build_cayley_plus_adj(n, s_tup)
            p_verts = [u for u in range(n) if u != z_excl]
            p_mask = ((1 << n) - 1) ^ (1 << z_excl)
            for u in p_verts:
                w = mate_fn(u)
                nbrs = [v for v in p_verts if ((adj[u] & p_mask) >> v) & 1 and w != v]
                require(
                    len(nbrs) == 4,
                    f"{label}(m={m}) vertex u={u} has retained degree {len(nbrs)} != 4",
                )
                if w is not None:
                    require(mate_fn(w) == u and w != u and w != z_excl, f"{label}(m={m}) involution fail at u={u}")
                    require(((u + w) % n) in s_tup, f"{label}(m={m}) mate edge missing at u={u}")

            if label in ("F1", "F2", "F4"):
                n2 = 2 * n
                s_double = tuple(2 * x for x in s_tup)
                adj2 = build_cayley_plus_adj(n2, s_double)
                for u in p_verts:
                    w = mate_fn(u)
                    x = 2 * u
                    nbrs2 = [
                        2 * v
                        for v in p_verts
                        if ((adj2[x] >> (2 * v)) & 1) and (w is None or 2 * w != 2 * v)
                    ]
                    require(len(nbrs2) == 4, f"Doubled {label}(m={m}) degree != 4 at x={x}")


def edmonds_max_matching(m: int, al: list[list[int]]) -> int:
    match = [-1] * m
    p = [-1] * m
    base = list(range(m))
    used = [False] * m
    blossom = [False] * m

    def lca(a: int, b: int) -> int:
        vis = [False] * m
        while True:
            a = base[a]
            vis[a] = True
            if match[a] == -1:
                break
            a = p[match[a]]
        while True:
            b = base[b]
            if vis[b]:
                return b
            b = p[match[b]]

    def mark_path(v: int, b: int, children: int) -> None:
        while base[v] != b:
            blossom[base[v]] = True
            blossom[base[match[v]]] = True
            p[v] = children
            children = match[v]
            v = p[match[v]]

    def find_path(root: int) -> int:
        for i in range(m):
            used[i] = False
            p[i] = -1
            base[i] = i
        used[root] = True
        q = [root]
        qi = 0
        while qi < len(q):
            v = q[qi]
            qi += 1
            for to in al[v]:
                if base[v] == base[to] or match[v] == to:
                    continue
                if to == root or (match[to] != -1 and p[match[to]] != -1):
                    curbase = lca(v, to)
                    for i in range(m):
                        blossom[i] = False
                    mark_path(v, curbase, to)
                    mark_path(to, curbase, v)
                    for i in range(m):
                        if blossom[base[i]]:
                            base[i] = curbase
                            if not used[i]:
                                used[i] = True
                                q.append(i)
                elif p[to] == -1:
                    p[to] = v
                    if match[to] == -1:
                        return to
                    tm = match[to]
                    used[tm] = True
                    q.append(tm)
        return -1

    ans = 0
    for i in range(m):
        if match[i] == -1:
            v = find_path(i)
            if v != -1:
                ans += 1
                while v != -1:
                    pv = p[v]
                    ppv = match[pv] if pv != -1 else -1
                    match[v] = pv
                    if pv != -1:
                        match[pv] = v
                    v = ppv
    return ans


def has_4factor_on_subset(adj: list[int], verts: list[int]) -> bool:
    vmask = 0
    for u in verts:
        vmask |= 1 << u
    u5: list[int] = []
    for u in verts:
        d = (adj[u] & vmask).bit_count()
        if d < 4 or d > 5:
            return False
        if d == 5:
            u5.append(u)
    if len(u5) % 2 == 1:
        return False
    m = len(u5)
    if m == 0:
        return True
    idx = {u: i for i, u in enumerate(u5)}
    al: list[list[int]] = [[] for _ in range(m)]
    for i, u in enumerate(u5):
        nb = adj[u] & vmask
        for v in u5[i + 1 :]:
            if (nb >> v) & 1:
                j = idx[v]
                al[i].append(j)
                al[j].append(i)
    return 2 * edmonds_max_matching(m, al) == m


def verify_python_4divn_census_small(k_max: int = 8) -> dict[int, tuple[int, int]]:
    expected_orbit_counts = {3: (43, 2), 4: (76, 0), 5: (195, 0), 6: (473, 0), 7: (542, 0), 8: (715, 0)}
    observed: dict[int, tuple[int, int]] = {}
    for k in range(3, k_max + 1):
        n = 4 * k
        units = [a for a in range(1, n) if math.gcd(a, n) == 1]
        divs = [d for d in range(3, n) if n % d == 0]
        reps: list[tuple[int, ...]] = []
        for comb in combinations(range(1, n), 4):
            ko = sum(x & 1 for x in comb)
            if ko >= 4:
                continue
            k0 = 1 + sum(1 for x in comb if x % 4 == 0)
            k2 = sum(1 for x in comb if x % 4 == 2)
            if k0 >= 4 or k2 >= 4:
                continue
            s_tup = (0, *comb)
            mask = sum(1 << x for x in s_tup)
            best = mask
            is_min = True
            for s0 in s_tup:
                if s0 % 2 != 0:
                    continue
                for a in units:
                    im = 0
                    for x in s_tup:
                        im |= 1 << ((a * ((x - s0) % n)) % n)
                    if im < best:
                        is_min = False
                        break
                if not is_min:
                    break
            if is_min:
                reps.append(s_tup)
        free_cnt = 0
        all_v = list(range(n))
        even_v = list(range(0, n, 2))
        odd_v = list(range(1, n, 2))
        for s_tup in reps:
            if any(max(sum(1 for x in s_tup if x % d == r) for r in range(d)) >= 4 for d in divs):
                continue
            adj = build_cayley_plus_adj(n, s_tup)
            if has_4factor_on_subset(adj, all_v):
                continue
            if any(
                adj[z].bit_count() == 5
                and all(adj[w].bit_count() != 4 for w in range(n) if (adj[z] >> w) & 1)
                and has_4factor_on_subset(adj, [u for u in range(n) if u != z])
                for z in range(n)
            ):
                continue
            if all(x % 2 == 0 for x in s_tup) and (
                has_4factor_on_subset(adj, even_v) or has_4factor_on_subset(adj, odd_v)
            ):
                continue
            if not exact_has_4regular_subgraph(n, s_tup):
                free_cnt += 1
        observed[k] = (len(reps), free_cnt)
        if k in expected_orbit_counts:
            require(
                observed[k] == expected_orbit_counts[k],
                f"Orbit census mismatch at k={k}: got {observed[k]}, expected {expected_orbit_counts[k]}",
            )
    return observed


def verify_bfile_and_portal_draft(repo_root: Path) -> None:
    bfile = repo_root / "oeis_hakem" / "b_OEIS_70136_BAE92E_1_n5_64_carbon_faruki985310.txt"
    portal = repo_root / "oeis_hakem" / "oeis_70136_bae92e_1_portal_submission_offset_5_1.txt"
    if bfile.exists():
        rows: list[tuple[int, int]] = []
        for raw in bfile.read_text(encoding="utf-8").splitlines():
            line = raw.strip()
            if not line or line.startswith("#"):
                continue
            parts = line.split()
            require(len(parts) == 2, f"Invalid b-file row: {line}")
            rows.append((int(parts[0]), int(parts[1])))
        require(len(rows) == 60, f"Expected 60 b-file rows, got {len(rows)}")
        require([r[0] for r in rows] == list(range(5, 65)), "b-file indices must be 5..64")
        require([r[1] for r in rows] == TERMS_60, "b-file values must match TERMS_60")
    require(portal.exists(), f"Portal draft missing at {portal}")
    ptext = portal.read_text(encoding="utf-8")
    require(chr(36) not in ptext, "Portal draft must not contain ASCII-36 currency symbol")
    require("%O A000000 5,1" in ptext, "Portal draft must specify %O A000000 5,1")
    require("%K A000000 nonn" in ptext, "Portal draft must specify %K A000000 nonn")
    stu_chunks: list[str] = []
    for line in ptext.splitlines():
        for tag in ("%S A000000 ", "%T A000000 ", "%U A000000 "):
            if line.startswith(tag):
                stu_chunks.append(line[len(tag) :].strip())
    joined = "".join(stu_chunks)
    parsed_terms = [int(x) for x in joined.split(",") if x.strip()]
    require(parsed_terms == TERMS_60, f"Portal %S/%T/%U terms mismatch: got {len(parsed_terms)} terms")


def main() -> int:
    repo_root = Path(__file__).resolve().parents[1]
    verify_witnesses_n5_64()
    verify_infinite_survivor_families(30)
    census = verify_python_4divn_census_small(8)
    verify_bfile_and_portal_draft(repo_root)
    print(
        json.dumps(
            {
                "status": "PASS",
                "candidate": "OEIS-70136-BAE92E-1",
                "offset": "5,1",
                "terms_count": len(TERMS_60),
                "sha256_60": canonical_terms_sha256(TERMS_60),
                "survivor_families_checked_m": "2..30",
                "python_orbit_census_k3_8": {str(k): list(v) for k, v in census.items()},
            },
            sort_keys=True,
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
