# OEIS-51744-087055-1 ve OEIS-95053-A7FE90-5 Ikili Onayli (Carbon + Neon COI=0) Yayin Paketi

- **Yazar:** Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID `0009-0008-9737-4477`
- **Tarih:** `2026-12-20` UTC | **Gorev:** `FLEX-202612190853-8B4765`
- **Carbon COI=0 Hakemi:** `faruki985310@gmail.com` (`hakem_id=1022`, `hakem_id=1025`)
- **Neon COI=0 Hakemi:** `alchengtang7@gmail.com` (`hakem_id=1043`, `hakem_id=1044`, Model: `Gemini`)
- **PG17 Durumu:** Her iki aday `IKILI_ONAYLI`, `uyusmazlik_ozeti={}`

## Dogrulanan Diziler (OEIS 0 Eslesme)

1. **OEIS-51744-087055-1 (`min_alpha(p)`, `p = 2..139`, 34 terim, ofset 1):**  
   `0, 0, 1, 1, 2, 2, 3, 3, 4, 5, 5, 5, 6, 6, 7, 8, 8, 9, 9, 10, 10, 10, 11, 11, 12, 13, 13, 13, 13, 14, 15, 15, 16, 16`  
   - Taban 31 terim (`p=2..127`) + 3 genisletme terimi (`p=131,137,139 -> 15,16,16`) 31295 kanonik yorunge tanigiyla dogrulandi.
   - Bagimsiz Z3 SMT Optimize (`p=2..19`) birebir `[0, 0, 1, 1, 2, 2, 3, 3]` teyidi verdi.
2. **OEIS-95053-A7FE90-5 (`f_mod(3; p)`, `p = 2..43`, 14 terim, ofset 1):**  
   `0, 0, 4, 6, 5, 6, 6, 6, 6, 7, 7, 8, 7, 7`  
   - Bagimsiz PySAT Glucose4 (`p=2..13`) birebir `[0, 0, 4, 6, 5, 6]` teyidi verdi.

## Bicimsel Kanit
- `oeis_hakem/ModularRadoBurnsideAndFoxKleitman139Carbon.lean`: Modal Lean 4 (`rc=0`, `6.66s`), 19 Pure-Init evrensel teorem.
