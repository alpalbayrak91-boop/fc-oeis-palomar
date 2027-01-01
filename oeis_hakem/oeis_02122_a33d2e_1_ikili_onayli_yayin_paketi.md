# OEIS-02122-A33D2E-1 Ikili Onayli (NEON #813 + CARBON #910) OEIS Yayin Paketi

- **Aday ID:** `OEIS-02122-A33D2E-1` (`durum = IKILI_ONAYLI`)
- **Uretici:** `alpeinstein2018@gmail.com` | **NEON Hakem:** `#813` (`selmanbey72@gmail.com`) | **CARBON Hakem:** `#910` (`mahmutmaho3169@gmail.com`, COI=0)
- **Yerel OEIS 2026-01 (392,167 dizi):** `0` eslesme | **Canli OEIS JSON API (`HTTP 200`):** `0` eslesme (`CANLI_OEIS_TEMIZ`)
- **Maliyet:** `0.0000 USD`

## OEIS Standart Alan Taslagi (`oeis.org/edit/new`)

- **NAME (`%N`):** Number of unlabeled trees T on n vertices whose leaves alone 2-bootstrap percolate V(T).
- **OFFSET (`%O`):** `1,5`
- **DATA (`%S`, `%T`, `%U`, n = 1..32):**
  `1, 1, 1, 1, 2, 3, 6, 9, 19, 33, 72, 132, 295, 583, 1319, 2733, 6239, 13436, 30929, 68457, 158730, 358861, 837787, 1924658, 4522157, 10520453, 24866961, 58434018, 138885232, 329041634, 786051222, 1874969479`
- **b-file (`n = 1..100`):** `oeis_hakem/b_OEIS_02122_A33D2E_1_n1_100_carbon_mahmutmaho3169.txt` (SHA-256: `63a7c029ddae1d4bc840169e14108727db255d89bf67eedc29e1d9766cc7c1e5`)
- **COMMENTS (`%C`):**
  - In 2-neighbor bootstrap percolation on a finite simple graph G, starting from an initial infected set A_0, at each step every uninfected vertex with at least 2 infected neighbors becomes infected. For a tree T, a vertex v has deg(v) <= 1 if it is a leaf (taking L(K_1) = V(K_1) for n = 1). Since no vertex of degree <= 1 can ever acquire 2 infected neighbors, every 2-percolating set of T must contain L(T); hence a(n) counts unlabeled trees achieving equality m_2(T) = |L(T)| in the minimum percolating set size m_2(T).
  - Structural characterization (formalized in Lean 4 + Mathlib, `TreeLeaf2BootstrapPercolationCarbon.lean`, 0 `sorryAx`): L(T) 2-percolates V(T) if and only if V(T) \ L(T) contains no nonempty subset S (necessarily of size >= 2) in which every vertex u in S has at most one neighbor outside S. Consequently, every series-reduced (homeomorphically irreducible) tree (no vertex of degree 2, A000014) 2-percolates from its leaves, so A000014(n) <= a(n) <= A000055(n) for all n >= 1.
  - Asymptotics: a(n) ~ c * gamma^n * n^(-5/2), where rho = 1/gamma = 0.38546333410442802099148139902752319... and gamma = 2.59428047112020367805999705519964076... are determined by the exact algebraic Jacobian singularity equation (1 - B(rho))^2 - (A(rho) - rho)*(1 - B(rho)) - B(rho) + rho*B(rho)/A(rho) = 0 with A(rho) = 0.68841376839652886846495647653811147... and B(rho) = 0.40164857957062259043179846634319123... Since gamma < 2.95576528565... (Otter's tree constant, A051491), the fraction of unlabeled trees on n vertices whose leaves 2-percolate decays exponentially as (0.87770178...)^n.
- **LINKS / REFERENCES (`%H`):**
  - R. A. Beeler, R. Keaton, and F. Norwood, *Deterministic bootstrap percolation on trees*, The Art of Discrete and Applied Mathematics, 5(2) (2022), #P2.08; DOI: 10.26493/2590-9770.1344.20c.
  - R. Otter, *The Number of Trees*, Annals of Mathematics, 49(3) (1948), 583-599.
  - E. Riedl, *Largest and Smallest Minimal Percolating Sets in Trees*, Electronic Journal of Combinatorics, 19(1) (2012), #P64; DOI: 10.37236/2152.
- **FORMULA (`%F`):**
  - G.f. T(x) = sum_{n>=1} a(n) x^n satisfies Otter's dissimilarity equation
    T(x) = A(x) + x*(A(x) + B(x)) - A(x)*B(x) - (A(x)^2 - A(x^2))/2,
    where A(x) and B(x) satisfy the coupled Euler-transform system
    B(x) = x * A(x) * exp(sum_{m>=1} B(x^m)/m),
    A(x) = x + x * (exp(sum_{m>=1} A(x^m)/m) - 1 - A(x)) * exp(sum_{m>=1} B(x^m)/m).
- **EXAMPLE (`%e`):**
  - For n = 4, of the A000055(4) = 2 trees, the star K_{1,3} percolates from its 3 leaves in 1 step, whereas the path P_4 has leaves {v_1, v_4} and internal vertices {v_2, v_3} each adjacent to only 1 leaf, so a(4) = 1.
  - For n = 5, of the A000055(5) = 3 trees, K_{1,4} and the broom (K_{1,3} with one edge subdivided) percolate, whereas P_5 does not, so a(5) = 2.
- **PROG (`%o`, Python):**
  ```python
  def A_oeis_02122_list(max_n):
      A, B = [0]*(max_n+1), [0]*(max_n+1)
      def euler(F, m):
          c = [0]*(m+1)
          for d in range(1, m+1):
              if F[d]:
                  for j in range(d, m+1, d): c[j] += d*F[d]
          M = [1] + [0]*m
          for k in range(1, m+1):
              M[k] = sum(c[j]*M[k-j] for j in range(1, k+1)) // k
          return M
      for n in range(1, max_n+1):
          MA, MB = euler(A, n-1), euler(B, n-1)
          B[n] = sum(A[i]*MB[n-1-i] for i in range(1, n))
          A[n] = 1 if n == 1 else sum((MA[i]-(i==0)-A[i])*MB[n-1-i] for i in range(n))
      return [A[n]+A[n-1]+B[n-1]-sum(A[i]*B[n-i] for i in range(1, n))
              -(sum(A[i]*A[n-i] for i in range(1, n))-(A[n//2] if n%2==0 else 0))//2
              for n in range(1, max_n+1)]
  ```
- **CROSSREFS (`%Y`):** Cf. A000055 (all unlabeled trees), A000014 (series-reduced trees, subset), A000081 (rooted trees), A051491.
- **KEYWORDS (`%K`):** `nonn`
- **AI DISCLOSURE:** Sequence discovered and dual-verified via independent symbolic generating-function and exhaustive tree-enumeration algorithms with human curation by Alp Albayrak (ORCID 0009-0008-9737-4477).
