# Kourovka 20.52 — Burnside Odd-Order Class-Number Congruence Modulo 16

Standalone Lean 4 (`v4.37.0-rc1`) formal proof of `Kourovka.«20.52».kourovka_20_52.variants.burnside`
from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Kourovka/20_52.lean):

> **Theorem (W. Burnside, 1911, Ch. XXII, §222).** For every finite group `G` of odd order,
> `Nat.card G ≡ Nat.card (ConjClasses G) [MOD 16]`.

## Verification & Registry Submission

- Check Lean module headers and line bounds: `python3 scripts/check-lean-sources.py`
- Run sandboxed 3-kernel verification (`Lean default`, `nanoda`, `con-ron`): `./scripts/verify-comparator.sh`
- Submit to the Palomar Registry via <https://submit.palomar-registry.org/>.

## Author & License

Author: Alp Albayrak (Istanbul, Turkiye). AI assistance disclosed in `formalization.yaml`.
Licensed under Apache-2.0 (`LICENSE`).
