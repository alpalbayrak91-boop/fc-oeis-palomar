# OEIS Publication Draft — `OEIS-70136-BAE92E-1` (`IKILI_ONAYLI`, Offset `5,1`, 60 Exact Terms `n = 5..64`)

## 1. COI=0 Dual-Referee Audit Summary
- **Candidate ID**: `OEIS-70136-BAE92E-1`
- **Producer**: `keremp309@gmail.com` (`SAAT-keremp309-202612071520-T6`)
- **NEON Blind Referee**: `gugilokan7` (`hakem_id = 818`, `ONAY`, 36/36 terms `n = 5..40`)
- **CARBON Blind Referee**: `faruki985310@gmail.com` (`hakem_id = 916` + exact exhaustive extension to `n = 5..64`, 60/60 terms, `COI = 0`)
- **OEIS Novelty Check**:
  - Local 392,167-sequence OEIS snapshot (Jan 2026): **0 matches** across 3 sliding windows.
  - Live OEIS JSON API (`https://oeis.org/search?q=...&fmt=json`, HTTP 200): **0 matches** across 4 queries.
- **Mandatory Offset Correction**: The PG17 row stores `ofset = 1`, but because the sequence starts at $n = 5$ ($a(5) = 8$; simple 4-regular graphs require at least 5 vertices), the OEIS submission **must** set `%O 5,1`.
- **Internal Prefix/Duplicate Consolidation**: `OEIS-70136-BAE92E-1` (extended to 60 terms `n = 5..64`) strictly supersedes 4 duplicate/prefix rows in `alplab_oeis_adaylari`, which **must not** be submitted separately:
  1. `OEIS-64322-C47801-1` (`n = 5..18`, 14-term prefix, `ADAY`)
  2. `OEIS-51947-2C399B-1` (`n = 5..24`, 20-term prefix, `ADAY`)
  3. `OEIS-65126-8780F6-1` (`n = 5..32`, 28-term prefix, `NEON_ONAY`)
  4. `OEIS-45753-24BE47-1` (`n = 5..40`, identical 36-term SHA-256 `e40bf020...`, `ADAY`)

## 2. OEIS Draft Entry Fields
- **%N** `Maximum number of edges in a simple Cayley sum graph Cay+(Z_n, S) on Z_n containing no 4-regular subgraph, for n >= 5.`
- **%S** `8,11,12,15,16,21,20,27,24,31,28,31,32,41,36,39,40,51,44,47,48,61,52,55,56`
- **%T** `71,60,63,64,81,68,71,72,91,76,79,80,101,84,87,88,111,92,95,96,121,100,103`
- **%U** `104,131,108,111,112,141,116,119,120,151,124,127`
- **%O** `5,1`
- **%C**
  - `For S subseteq Z_n = {0, 1, ..., n-1}, Cay+(Z_n, S) has vertex set Z_n and undirected simple edges {u, v} with u != v and (u + v) mod n in S (self-loops 2u == s mod n are omitted).`
  - `A 4-regular subgraph means a nonempty simple subgraph H = (V_H, E_H) with deg_H(v) = 4 for every v in V_H (not necessarily induced and not necessarily spanning).`
  - `Motivated by the Erdos-Sauer 3-to-4-regular subgraph problem (Pyber, Rodl, and Szemeredi 1995; Janzer and Sudakov 2023) and Erdos Problem #585 on graphs without two edge-disjoint cycles on the same vertex set (Chakraborti, Janzer, Methuku, and Montgomery 2025).`
  - `When n is even, any 4 odd elements in S generate 4 edge-disjoint perfect matchings (hence a spanning 4-regular subgraph), so every 4-regular-free subset satisfies |S_odd| <= 3.`
  - `For all n = 4k + 2 >= 10, the extremal witness S = {0, 2, 4, 6, 2k + 1} achieves (5n - 8)/2 edges and has minimum degree 4 (its 4-core is all n vertices, with 8 vertices of degree 4 and n - 8 vertices of degree 5) and a feasible LP fractional 4-factor relaxation, yet contains no integral 4-regular subgraph.`
  - `Conjectured closed form for all n >= 5 (verified exhaustively for 5 <= n <= 64): a(n) = 2n - 2 for odd n; a(6) = 11 and a(n) = (5n - 8)/2 for n == 2 (mod 4), n >= 10; a(12) = 27 (sporadic witness S = {0, 1, 4, 6, 7}) and a(n) = 2n - 1 for all other n == 0 (mod 4).`
- **%H**
  - `D. Chakraborti, O. Janzer, A. Methuku, and R. Montgomery, <a href="https://arxiv.org/abs/2404.07190">Edge-disjoint cycles with the same vertex set</a>, Adv. Math. 469 (2025), 110228.`
  - `O. Janzer and B. Sudakov, <a href="https://arxiv.org/abs/2204.12455">Resolution of the Erdos-Sauer problem on regular subgraphs</a>, Forum Math. Pi 11 (2023), e19.`
  - `L. Pyber, V. Rodl, and E. Szemeredi, <a href="https://doi.org/10.1006/jctb.1995.1004">Dense graphs without 3-regular subgraphs</a>, J. Combin. Theory Ser. B 63 (1995), 41-54.`
- **%e**
  - `For n = 5, S = {0, 1, 2, 3} gives 4 * 2 = 8 edges (isomorphic to K_5 minus a 2-edge path, 4-core empty), while S = Z_5 gives K_5 (4-regular), so a(5) = 8.`
  - `For n = 10, S = {0, 2, 4, 6, 5} gives 4 * 4 + 5 = 21 edges with degree sequence (4^8, 5^2) and no 4-regular subgraph, so a(10) = 21.`
  - `For n = 12, S = {0, 1, 4, 6, 7} gives 3 * 5 + 2 * 6 = 27 edges with degree sequence (4^6, 5^6) and no 4-regular subgraph, exceeding the empty-4-core family S = {0, 1, 3, 5} (23 edges), so a(12) = 27.`
- **%K** `nonn`

## 3. Complete 60-Term Exhaustively Verified Table (`n = 5..64`)

| `n` | `a(n)` | Canonical Extremal Witness `S_n` | `|4-core|` | `n` | `a(n)` | Canonical Extremal Witness `S_n` | `|4-core|` |
|---:|---:|---|---:|---:|---:|---|---:|
| 5 | 8 | `{0,1,2,3}` | 0 | 35 | 68 | `{0,1,2,3}` | 0 |
| 6 | 11 | `{0,1,3,5}` | 0 | 36 | 71 | `{0,1,3,5}` | 0 |
| 7 | 12 | `{0,1,2,3}` | 0 | 37 | 72 | `{0,1,2,3}` | 0 |
| 8 | 15 | `{0,1,3,5}` | 0 | 38 | 91 | `{0,2,4,6,19}` | 38 |
| 9 | 16 | `{0,1,2,3}` | 0 | 39 | 76 | `{0,1,2,3}` | 0 |
| 10 | 21 | `{0,2,4,6,5}` | 10 | 40 | 79 | `{0,1,3,5}` | 0 |
| 11 | 20 | `{0,1,2,3}` | 0 | 41 | 80 | `{0,1,2,3}` | 0 |
| 12 | 27 | `{0,1,4,6,7}` | 12 | 42 | 101 | `{0,2,4,6,21}` | 42 |
| 13 | 24 | `{0,1,2,3}` | 0 | 43 | 84 | `{0,1,2,3}` | 0 |
| 14 | 31 | `{0,2,4,6,7}` | 14 | 44 | 87 | `{0,1,3,5}` | 0 |
| 15 | 28 | `{0,1,2,3}` | 0 | 45 | 88 | `{0,1,2,3}` | 0 |
| 16 | 31 | `{0,1,3,5}` | 0 | 46 | 111 | `{0,2,4,6,23}` | 46 |
| 17 | 32 | `{0,1,2,3}` | 0 | 47 | 92 | `{0,1,2,3}` | 0 |
| 18 | 41 | `{0,2,4,6,9}` | 18 | 48 | 95 | `{0,1,3,5}` | 0 |
| 19 | 36 | `{0,1,2,3}` | 0 | 49 | 96 | `{0,1,2,3}` | 0 |
| 20 | 39 | `{0,1,3,5}` | 0 | 50 | 121 | `{0,2,4,6,25}` | 50 |
| 21 | 40 | `{0,1,2,3}` | 0 | 51 | 100 | `{0,1,2,3}` | 0 |
| 22 | 51 | `{0,2,4,6,11}` | 22 | 52 | 103 | `{0,1,3,5}` | 0 |
| 23 | 44 | `{0,1,2,3}` | 0 | 53 | 104 | `{0,1,2,3}` | 0 |
| 24 | 47 | `{0,1,3,5}` | 0 | 54 | 131 | `{0,2,4,6,27}` | 54 |
| 25 | 48 | `{0,1,2,3}` | 0 | 55 | 108 | `{0,1,2,3}` | 0 |
| 26 | 61 | `{0,2,4,6,13}` | 26 | 56 | 111 | `{0,1,3,5}` | 0 |
| 27 | 52 | `{0,1,2,3}` | 0 | 57 | 112 | `{0,1,2,3}` | 0 |
| 28 | 55 | `{0,1,3,5}` | 0 | 58 | 141 | `{0,2,4,6,29}` | 58 |
| 29 | 56 | `{0,1,2,3}` | 0 | 59 | 116 | `{0,1,2,3}` | 0 |
| 30 | 71 | `{0,2,4,6,15}` | 30 | 60 | 119 | `{0,1,3,5}` | 0 |
| 31 | 60 | `{0,1,2,3}` | 0 | 61 | 120 | `{0,1,2,3}` | 0 |
| 32 | 63 | `{0,1,3,5}` | 0 | 62 | 151 | `{0,2,4,6,31}` | 62 |
| 33 | 64 | `{0,1,2,3}` | 0 | 63 | 124 | `{0,1,2,3}` | 0 |
| 34 | 81 | `{0,2,4,6,17}` | 34 | 64 | 127 | `{0,1,3,5}` | 0 |
