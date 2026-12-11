# Erdos 912 (Selfridge) Lean 4.37.0-rc1 Tam Kanit ve Dogrulama Raporu

- **Kunye:** Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
- **Tarih / Paket:** 2026-12-11 / `SAAT-parska97-202612110335`
- **Konu:** `KONU-3-LEAN4-META-DENETIM`
- **Gercek Model:** Gemini
- **Maliyet:** 0.0000 USD

## 1. Ozet

Onceki turdan devralinan `GOREV-ERDOS912-KAPAMA` isi kapatildi. `google-deepmind/formal-conjectures` deposundaki `FormalConjectures/ErdosProblems/912.lean` (blob SHA `23beef719ecfc3f6aea77738511b565e9c05382e`, 0 acik PR, 0 Palomar kaydi, upstream `main` uzerinde `formal_proof` baglantisi yok) icindeki `@[category research solved]` teoremi **`Erdos912.erdos_912.variants.selfridge`** kosulsuz ve evrensel olarak Lean 4.37.0-rc1 + Mathlib ile kanitlandi ve tum makine dogrulama kapilarindan gecti.

- **Ne Kanitlandi:** `h n = (n !).factorization.frange.card` icin `(fun n => (h n : ℝ)) =Θ[atTop] (fun n => (n / Real.log n) ^ (1 / 2 : ℝ))` (Erdos-Selfridge 1982, [Er82c]).
- **Ne Kanitlanmadi:** Acik asimptotik sabit sanisi `erdos_912` (`∃ c > 0, h(n) ~ c * (n / log n)^(1/2)`) ve Tao sezgisel sabiti `erdos_912.variants.tao` (`c = sqrt(2 * pi)`) kanitlanmadi.

## 2. Giderilen Hatalar (v4 -> v8)

1. `shifted_SA_sq_le_G`: kullanilmayan degisken uyarisi (`hZ` -> `_hZ`, `-DwarningAsError=true`).
2. `harmonicDecomp_mem`: `rw [← h2]` yerine `conv_rhs => rw [← h2]` (carpan ussunde `n` yerine `m * n'` ikamesi onlendi).
3. `shifted_harmonic_decomp_le`: cekirdek `whnf` zaman asimi, `let g : (ℕ × ℕ) × ℕ → ℝ` ve polimorfik `hprod_eq` + acik `Finset.sum_image` + `Finset.mem_product`/`Finset.mem_filter` transferiyle giderildi (varsayilan 200000 heartbeat altinda hizli derleme).
4. `primes_interval_card_ge`: `x_real / 2 ≤ x` yerine `(9 / 10 : ℝ) * x_real ≤ x` kullanilarak `3/10 * 9/10 = 27/100 > 1/4` alt siniri kapatildi.
5. `collision_sum_le_shifted`: `hk_lt`, `hdiff_lt`, `log n < n / 4` (`n / 16` ve `log 16 = 2 * log 4` ile), `hcast` yeniden yazimi, `Finset.mem_coe` ve `hshift_eq` ikame cakismasi giderildi.
6. `alplab_lean_kapisi.py denetle` kapi uyumu icin dosya sonundaki `#print axioms` meta-komutu kaldirildi (`alplab_lean_kapisi.py` aksiyom kontrolunu kendi sarmalayicisiyla calistirir).

## 3. Dosya ve Makine Dogrulama Matrisi

| Dosya | Boyut | SHA-256 | Dogrulama |
|---|---:|---|---|
| `formal_conjectures/erdos_912_selfridge_palomar/Erdos912Selfridge.lean` | 154886 B | `abc440b0ebf5eb27c45154cee06f6908f6ce91a5de4cde98068f43a2398c3736` | `lean --trust=0 -DwarningAsError=true` EXIT=0; `#print axioms`: `[propext, Classical.choice, Quot.sound]`; `alplab_lean_kapisi.py denetle --zaman-asimi 420`: `GECTI KABUL_GERCEK_TRUST0` (`KAPI_EXIT=0`) |
| `formal_conjectures/erdos_912_selfridge_palomar/Solution.lean` | 154886 B | `abc440b0ebf5eb27c45154cee06f6908f6ce91a5de4cde98068f43a2398c3736` | `Erdos912Selfridge.lean` birebir Palomar kopyasi |
| `formal_conjectures/erdos_912_selfridge_palomar/Challenge.lean` | 1184 B | `7f481cf3c213ff22c05103a2db25eb123fb3f86061b82bef1a03c09e62b5ee51` | `lean --trust=0` EXIT=0 |
| `formal_conjectures/erdos_912_selfridge_palomar/comparator_config.json` | 506 B | `814635339830bdf697799fec98b3c4e93d0007b1834d1b42d39d52e7b53f7cd0` | Palomar comparator yapilandirmasi |
| `formal_conjectures/erdos_912_selfridge_palomar/verify_erdos912_selfridge.py` | 2289 B | `b95d4474926f5bb0ecc3e834bb5fac5006de4fb9a9b5ef6e54a1858911391a00` | `python3 verify_erdos912_selfridge.py`: 3/3 PASS (`PY_EXIT=0`) |

## 4. Bagimsiz Sayisal Kontrol (`verify_erdos912_selfridge.py`)

- `n = 1..30` icin Legendre usleri ile dogrudan `math.factorial(n)` asal carpanlara ayirma sonucu birebir eslesti.
- `n = 1..20` OEIS A071626 oneki: `[0, 1, 1, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5]`.
- `h(n) / sqrt(n / log n)` oranlari (`n = 100..100000`): `2.3606 (100), 2.6757 (500), 2.5765 (1000), 2.6827 (5000), 2.6403 (10000), 2.6969 (25000), 2.7656 (50000), 2.7039 (100000)`.

## 5. Dogrulanmis Kaynak Linkleri

- Upstream Lean dosyasi (`FormalConjectures/ErdosProblems/912.lean`, blob SHA `23beef719ecfc3f6aea77738511b565e9c05382e`): https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/912.lean
- Erdos Problem #912: https://www.erdosproblems.com/912
- OEIS A071626: https://oeis.org/A071626
- R. Heyman & M. R. Miraj, *On Some Floor Function Sets*, arXiv:2309.16072v4: https://arxiv.org/html/2309.16072v4
- Erdos Problem a Day #912: https://erdosproblemaday.com/report/912
