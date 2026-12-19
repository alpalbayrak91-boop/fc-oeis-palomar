"""Clean-room Carbon COI=0 Referee Verifier for OEIS-51744-087055-1 (n=1..34, p=2..139) and OEIS-95053-A7FE90-5 (n=1..14, p=2..43).

Zero ast.Assert statements and zero ASCII-36 characters.
"""
from __future__ import annotations

import ast
import hashlib
from pathlib import Path

PRIMES_34 = [
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67,
    71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139,
]

MIN_ALPHA_34 = [
    0, 0, 1, 1, 2, 2, 3, 3, 4, 5, 5, 5, 6, 6, 7, 8, 8, 9, 9,
    10, 10, 10, 11, 11, 12, 13, 13, 13, 13, 14, 15, 15, 16, 16,
]

FMOD_14 = [0, 0, 4, 6, 5, 6, 6, 6, 6, 7, 7, 8, 7, 7]

EXTREMAL_DUAL_WITNESSES_107_TO_139 = [
    (107, 13, (2, 41), [1, 8, 14, 36, 47, 61, 62, 63, 74, 75, 76, 89, 93], [1, 2, 3, 4, 7, 8, 28, 41, 42, 56, 85, 95, 102]),
    (109, 13, (3, 29), [1, 6, 14, 16, 33, 39, 50, 52, 54, 56, 66, 90, 91], [1, 3, 6, 16, 17, 18, 35, 36, 48, 70, 84, 101, 107]),
    (113, 14, (2, 10), [1, 3, 6, 9, 18, 21, 38, 54, 67, 70, 76, 82, 89, 112], [1, 3, 8, 9, 15, 22, 27, 44, 51, 57, 71, 78, 94, 97]),
    (127, 15, (2, 10), [1, 3, 11, 23, 35, 44, 45, 67, 69, 74, 85, 88, 96, 106, 113], [1, 3, 9, 15, 27, 52, 55, 61, 68, 81, 87, 90, 93, 113, 119]),
    (131, 15, (4, 21), [1, 5, 20, 38, 40, 65, 66, 67, 73, 91, 93, 110, 115, 116, 120], [1, 2, 4, 8, 32, 51, 64, 70, 79, 98, 106, 113, 114, 120, 128]),
    (137, 16, (2, 9), [1, 3, 31, 40, 42, 44, 45, 53, 60, 66, 70, 79, 104, 119, 121, 123], [1, 3, 9, 18, 19, 21, 22, 26, 38, 55, 60, 81, 84, 95, 127, 132]),
    (139, 16, (2, 15), [1, 4, 11, 19, 25, 32, 36, 61, 67, 75, 88, 93, 95, 102, 112, 130], [1, 2, 3, 4, 8, 20, 35, 42, 69, 75, 98, 105, 108, 121, 127, 135]),
]


def canonical_orbits(p: int) -> list[tuple[int, int]]:
    if p <= 3:
        return []
    inv = [0] * p
    for x in range(1, p):
        inv[x] = pow(x, p - 2, p)
    seen = set()
    orbs = []
    for a in range(2, p):
        for b in range(a, p):
            if (a + b) % p in (0, 1):
                continue
            c = p - 1
            best = None
            for u, v, w in ((a, b, c), (b, a, c), (a, c, b), (c, a, b), (b, c, a), (c, b, a)):
                iw = inv[p - w]
                ua = (u * iw) % p
                vb = (v * iw) % p
                if ua > vb:
                    ua, vb = vb, ua
                if 2 <= ua < p and 2 <= vb < p and (ua + vb) % p not in (0, 1):
                    if best is None or (ua, vb) < best:
                        best = (ua, vb)
            if best is not None and best not in seen:
                seen.add(best)
                orbs.append(best)
    orbs.sort()
    return orbs


def is_solution_free(p: int, a: int, b: int, wit: list[int], k: int) -> bool:
    sw = set(wit)
    if len(wit) != k or len(sw) != k or any(not (1 <= u < p) for u in sw):
        return False
    for x in wit:
        ax = (a * x) % p
        for y in wit:
            if (ax + b * y) % p in sw:
                return False
    return True


def exact_min_alpha_dyn2sec(p: int) -> int:
    if p <= 3:
        return 0
    orbs = canonical_orbits(p)
    m = p - 1
    g = next(r for r in range(2, p) if len({pow(r, i, p) for i in range(m)}) == m)
    val = [pow(g, i, p) for i in range(m)]
    idx_of = {val[i]: i for i in range(m)}

    def solve_orbit(a: int, b: int, cutoff: int) -> int:
        forb2 = [0] * m
        tri = [[] for _ in range(m)]
        seen3 = set()
        for i in range(m):
            ax = (a * val[i]) % p
            for j in range(m):
                z = (ax + b * val[j]) % p
                if z == 0:
                    continue
                pts = {i, j, idx_of[z]}
                if len(pts) == 2:
                    u, v = tuple(sorted(pts))
                    forb2[u] |= (1 << v)
                    forb2[v] |= (1 << u)
                elif len(pts) == 3:
                    t = tuple(sorted(pts))
                    if t not in seen3:
                        seen3.add(t)
                        u, v, w = t
                        tri[u].append((v, w))
                        tri[v].append((u, w))
                        tri[w].append((u, v))
        best_sz = 1
        for d in range(1, m // 2 + 1):
            if d * (best_sz + 1) > m or best_sz >= cutoff:
                break
            if (forb2[0] >> d) & 1:
                continue
            if 2 > best_sz:
                best_sz = 2
                if best_sz >= cutoff:
                    break
            dom = 0
            for u in range(2 * d, m - d + 1):
                dom |= (1 << u)
            dom &= ~(forb2[0] | forb2[d])
            for v, w in tri[0]:
                if v == d:
                    dom &= ~(1 << w)
                elif w == d:
                    dom &= ~(1 << v)
            compat0 = {}
            tmp = dom
            while tmp:
                lsb = tmp & -tmp
                u = lsb.bit_length() - 1
                tmp ^= lsb
                f = forb2[u] | lsb
                for s in range(1, d):
                    if u + s <= m - d:
                        f |= (1 << (u + s))
                    if u - s >= 2 * d:
                        f |= (1 << (u - s))
                compat0[u] = dom & ~f
            for v, w in tri[0]:
                if ((dom >> v) & 1) and ((dom >> w) & 1):
                    compat0[v] &= ~(1 << w)
                    compat0[w] &= ~(1 << v)
            for v, w in tri[d]:
                if ((dom >> v) & 1) and ((dom >> w) & 1):
                    compat0[v] &= ~(1 << w)
                    compat0[w] &= ~(1 << v)

            def expand(R: int, sz: int, P: int, compat: dict[int, int]) -> bool:
                nonlocal best_sz
                if sz > best_sz:
                    best_sz = sz
                    if best_sz >= cutoff:
                        return True
                if sz + P.bit_count() <= best_sz:
                    return False
                verts = []
                vcol = []
                rem = P
                col = 0
                while rem:
                    col += 1
                    cset = rem
                    while cset:
                        lsb = cset & -cset
                        u = lsb.bit_length() - 1
                        rem ^= lsb
                        cset ^= lsb
                        cset &= ~compat[u]
                        verts.append(u)
                        vcol.append(col)
                for idx in range(len(verts) - 1, -1, -1):
                    if sz + vcol[idx] <= best_sz:
                        return False
                    u = verts[idx]
                    P ^= (1 << u)
                    nR = R | (1 << u)
                    nP = P & compat[u]
                    if sz + 1 > best_sz:
                        best_sz = sz + 1
                        if best_sz >= cutoff:
                            return True
                    if sz + 1 + nP.bit_count() <= best_sz:
                        continue
                    nxt = {}
                    t2 = nP
                    while t2:
                        l2 = t2 & -t2
                        v = l2.bit_length() - 1
                        t2 ^= l2
                        nxt[v] = compat[v] & nP
                    for v, w in tri[u]:
                        if ((nP >> v) & 1) and ((nP >> w) & 1):
                            nxt[v] &= ~(1 << w)
                            nxt[w] &= ~(1 << v)
                    if expand(nR, sz + 1, nP, nxt):
                        return True
                return False

            expand(1 | (1 << d), 2, dom, compat0)
        return best_sz

    kmin = 999
    for oa, ob in orbs:
        sz = solve_orbit(oa, ob, kmin)
        if sz < kmin:
            kmin = solve_orbit(oa, ob, 999)
    return kmin


def parse_bfile(path: Path) -> list[tuple[int, int]]:
    rows = []
    for ln in path.read_text(encoding="utf-8").splitlines():
        s = ln.strip()
        if not s or s.startswith("#"):
            continue
        parts = s.split()
        rows.append((int(parts[0]), int(parts[1])))
    return rows


def check_zero_assert_and_ascii36(path: Path) -> str:
    raw = path.read_bytes()
    if 36 in raw:
        raise RuntimeError(f"ASCII-36 in {path.name}")
    if path.suffix == ".py":
        tree = ast.parse(raw.decode("utf-8"))
        if any(isinstance(n, ast.Assert) for n in ast.walk(tree)):
            raise RuntimeError(f"ast.Assert in {path.name}")
    return hashlib.sha256(raw).hexdigest()
