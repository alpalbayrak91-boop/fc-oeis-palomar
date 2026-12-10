"""
Independent Verifier-First check for FormalConjectures/ErdosProblems/1008.lean
Theorem: Erdos1008.erdos_1008.variants.folkman
  (n : N) :
    ((completeBipartiteGraph (Fin n) (Fin (n ^ 2))).edgeSet.ncard = n ^ 3) /\
      forall H <= completeBipartiteGraph (Fin n) (Fin (n ^ 2)),
        n ^ 2 + n.choose 2 < H.edgeSet.ncard -> cycleGraph 4 <= H

What this script verifies:
  1. Edge count of K_{n, n^2} equals n^3 for n = 0..10.
  2. Elementary inequality d <= 1 + C(d, 2) for all d = 0..500.
  3. Exhaustive check over all 2^8 = 256 subgraphs of K_{2, 4}: every subgraph
     with > 2^2 + C(2, 2) = 5 edges contains a C_4, and exact max C_4-free
     edge count is 5.
  4. Explicit tight C_4-free subgraphs of K_{n, n^2} achieving exactly
     n^2 + C(n, 2) edges for n = 1, 2, 3, 4, 5.
"""
import math
from itertools import combinations

# 1. Edge count of K_{n, n^2}
for n in range(11):
    edges = [(u, v) for u in range(n) for v in range(n * n)]
    assert len(edges) == n ** 3

# 2. Core double-counting inequality d <= 1 + C(d, 2)
for d in range(501):
    assert d <= 1 + math.comb(d, 2)

def has_c4_bipartite(n_left, n_right, adj_right):
    seen_pairs = set()
    for v in range(n_right):
        nbrs = sorted(adj_right[v])
        for u1, u2 in combinations(nbrs, 2):
            if (u1, u2) in seen_pairs:
                return True
            seen_pairs.add((u1, u2))
    return False

# 3. Exhaustive check for n = 2 (K_{2,4}, 8 edges, 256 subgraphs)
n = 2
bound = n * n + math.comb(n, 2)  # 4 + 1 = 5
max_c4_free = 0
for mask in range(1 << 8):
    adj = [[] for _ in range(4)]
    ecnt = 0
    for u in range(2):
        for v in range(4):
            if (mask >> (u * 4 + v)) & 1:
                adj[v].append(u)
                ecnt += 1
    c4 = has_c4_bipartite(2, 4, adj)
    if ecnt > bound:
        assert c4, f"Counterexample at mask={mask}: ecnt={ecnt} > {bound} without C_4"
    if not c4 and ecnt > max_c4_free:
        max_c4_free = ecnt
assert max_c4_free == bound

# 4. Tight C_4-free construction achieving n^2 + C(n, 2) for n = 1..5
# Assign each of the C(n,2) pairs {u1, u2} to a distinct right vertex (2 edges each),
# and assign 1 arbitrary edge to each remaining right vertex (n^2 - C(n,2) vertices).
# Total edges = 2 * C(n,2) + (n^2 - C(n,2)) = n^2 + C(n,2).
for n in range(1, 6):
    pairs = list(combinations(range(n), 2))
    assert len(pairs) <= n * n
    adj = [[] for _ in range(n * n)]
    for idx, (u1, u2) in enumerate(pairs):
        adj[idx] = [u1, u2]
    for idx in range(len(pairs), n * n):
        adj[idx] = [0]
    ecnt = sum(len(x) for x in adj)
    assert ecnt == n * n + math.comb(n, 2)
    assert not has_c4_bipartite(n, n * n, adj)

print("PASS: K_{n,n^2} edge counts n=0..10, d<=1+C(d,2) d=0..500, K_{2,4} exhaustive 256 subgraphs (max C4-free = 5), tight C4-free constructions n=1..5.")
