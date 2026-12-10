# OEIS Kanonik Yayin Paketi: OEIS-50929-6A78E1-3 (A395528 Sag Diyagonali, n = 1..23)

## 1. Soyagaci ve Mukerrer Klon Kapatma Ozeti (2026-12-10, Carbon COI=0 Denetimi)
- **Kanonik Kayit (`IKILI_ONAYLI`)**: `OEIS-50929-6A78E1-3` (`ofset=1`, `n=1..21`, `hakem_id=478` Neon `taylanyaylan78` ONAY + `hakem_id=479` Carbon `mahokardas1` ONAY). `b395528.txt` (`n=1..23`) ile Capraz Dogrulanmis b-dosyasi: `oeis_hakem/b_OEIS_50929_6A78E1_3_n1_23.txt`.
- **Kapatilan Budanmis / Yanki Klonlar (`RED`)**:
  - `OEIS-50151-050942-1`: `n=2..12` (11 terim `[1,1,2,1,4,9,21,45,2,13,90]`), `ofset=1` ile `(offset 2)` tanim celiskisi ($a(1)=1$ eksik) ve `OEIS-50929-6A78E1-3` kaydinin 11-terimlik budanmis alt-dilimi.
  - `OEIS-60145-A4131C-1`: `OEIS-KOR-HAKEM-CARBON-50929-6A78E1-3` oturumundan uretilen birebir ayni 21-terimli hakem-yanki klonu.
  - `OEIS-82754-C93B30-3`: `n=1..18` (18 terim) oncul kayit; 21-terimli `IKILI_ONAYLI` `OEIS-50929-6A78E1-3` tarafindan kapsandi.
- **Cift-Kahin OEIS Taramasi (2026-12-10)**:
  - Yerel Ocak 2026 kesiti (`hub_oeis_ara`, 392,167 dizi): `0` eslesme.
  - Canli OEIS JSON API (`https://oeis.org/search?q=1,1,1,2,1,4,9,21,45,2,13,90&fmt=json`, HTTP 200, `application/json`): `0` eslesme (`CANLI_OEIS_TEMIZ`).
  - **Zorunlu Ust-Ucgen Capraz Atfi**: Canli OEIS'e Mayis/Temmuz 2026'da eklenen `A395528` (*Triangle read by rows: T(n,k) is the number of unlabeled trees with n vertices and burning number k, for k = 1..ceiling(sqrt(n))*, Nevan Torres & Sean A. Irvine) kaydinin **sag diyagonali** (`T(n, ceiling(sqrt(n)))`) oldugu `%N`, `%F` ve `%Y` alanlarinda acikca belirtilmelidir.

## 2. OEIS Gonderim Taslagi (Hazir Metin)

```text
%I A000000
%S A000000 1,1,1,2,1,4,9,21,45,2,13,90,415,1550,4981,14774,2,20,237,2589,23134,163565,942542
%N A000000 Number of unlabeled trees on n vertices with burning number ceiling(sqrt(n)).
%C A000000 Rightmost term T(n, ceiling(sqrt(n))) of row n in triangle A395528.
%C A000000 Counts non-isomorphic trees of order n attaining the upper bound of the Bonato-Janssen-Roshanbin (2016) Graph Burning Conjecture.
%C A000000 At n = m^2 + 1 (where ceiling(sqrt(n)) jumps from m to m + 1), a(m^2 + 1) >= 2 for all m >= 3 because both the path P_{m^2+1} (maximum degree 2) and the balanced m-spider S(m^m) consisting of m arms of length m attached to a central vertex (maximum degree m) require m + 1 burning rounds. For n = 10, 17 (m = 3, 4), a(n) = 2 exactly; among spiders at n = 26 (m = 5), P_26 and S(5^5) are again the unique extremal spiders.
%H A000000 A. Bonato, J. Janssen, and E. Roshanbin, <a href="https://arxiv.org/abs/1507.06524">How to burn a graph</a>, Internet Mathematics 12 (2016), 85-100.
%H A000000 E. J. T. Leong, K. A. Sim, and W. C. Teh, <a href="https://doi.org/10.1016/j.dam.2026.09.014">Extremal trees with prescribed burning numbers</a>, Discrete Applied Mathematics 397 (2026), 126-139; <a href="https://arxiv.org/abs/2504.20427">arXiv:2504.20427</a> [math.CO].
%F A000000 a(n) = A395528(n, ceiling(sqrt(n))).
%F A000000 a(n) = A000055(n) - 2 for 5 <= n <= 9 (since every tree on 5..9 vertices has burning number 2 or 3, and for n >= 4 the only two unlabeled trees with burning number 2 are K_{1,n-1} and the subdivided star S(n-3,1)).
%F A000000 a(m^2 + 1) >= 2 for m >= 3.
%e A000000 For n = 4, both unlabeled trees (P_4 and K_{1,3}) have burning number 2 = ceiling(sqrt(4)), so a(4) = 2.
%e A000000 For n = 5, only P_5 has burning number 3 = ceiling(sqrt(5)) (while K_{1,4} and S(2,1) have burning number 2), so a(5) = 1.
%e A000000 For n = 10, the a(10) = 2 trees with burning number 4 = ceiling(sqrt(10)) are P_10 and the balanced 3-spider S(3,3,3).
%e A000000 For n = 17, the a(17) = 2 trees with burning number 5 = ceiling(sqrt(17)) are P_17 and the balanced 4-spider S(4,4,4,4).
%Y A000000 Cf. A000055, A395528 (rightmost diagonal).
%K A000000 nonn
%O A000000 1,4
```
