# Erdos Problem 912 — Erdos-Selfridge Two-Sided Order Bound (Lean 4.37.0-rc1 + Mathlib)

Formalization of `Erdos912.erdos_912.variants.selfridge` from `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/912.lean`, blob SHA `23beef719ecfc3f6aea77738511b565e9c05382e`).

## What Is Proved
- Unconditional two-sided asymptotic order bound `(fun n => (h n : ℝ)) =Θ[atTop] (fun n => (n / Real.log n) ^ (1 / 2 : ℝ))` for `h n = (n !).factorization.frange.card` (Erdos and Selfridge, 1982, [Er82c]).
- Uses Mathlib Chebyshev bounds, Selberg sieve quadratic-form diagonalization (`BoundingSieve`), multiplicative Euler product square-sum bounds, and Cauchy-Schwarz collision counting.
- Standard axioms only: `[propext, Classical.choice, Quot.sound]`. No `sorry`, no `native_decide`, no custom axioms.

## What Is NOT Proved
- The open asymptotic conjecture `erdos_912` (`∃ c > 0, h(n) ~ c * (n / log n)^(1/2)`).
- Tao's heuristic constant `erdos_912.variants.tao` (`c = sqrt(2 * pi)`).

## Machine Verification
- Lean 4.37.0-rc1 (`--trust=0 -DwarningAsError=true`): `EXIT=0`, axioms `[propext, Classical.choice, Quot.sound]`.
- Official gate `alplab_lean_kapisi.py denetle --aday Erdos912Selfridge.lean --zaman-asimi 420`: `GECTI KABUL_GERCEK_TRUST0` (`KAPI_EXIT=0`).
- Independent Python empirical check (`verify_erdos912_selfridge.py`): 3/3 unit tests PASS (`PY_EXIT=0`), cross-checking Legendre exponents against brute-force `n!` factorization (`n=1..30`), OEIS A071626 prefix (`n=1..20`), and `h(n) / sqrt(n / log n)` up to `n=100000`.

## Attribution
Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477.
Assisted by Gemini.
