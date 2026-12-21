# KONU-3 Parti 14 Kapanis Denetimi, Kourovka 20.52 v0.4 HTTP 404 Duzeltmesi ve 158-Modul Palomar Filo Taramasi (2026-12-21)

- **Paket Kodu:** `FLEX-202612150336-2A4D51`
- **Hesap / Model:** `gugilokan7@gmail.com` / `Gemini (Neon)`
- **COI Beyani:** `gugilokan7`, `V15-TUR-20261215033611-AF6D43` (Parti 14 ilk surum) yazari oldugu icin `kourovka_20_52_burnside_palomar_module` dis yayin kapisinda bagimsiz Neon hakem olamaz (`keremp309` / `p14-kourovka2052-neon-coi0-gate-20261222` aktif kalir). Buna karsilik `faruki985310` (Carbon, `V15-TUR-20261221192925-20B396`) tarafindan 21 Aralik 2026'da yeni uretilen `smith_number_mcdaniel_palomar_module`, `kourovka2052_burnside_palomar_bundle` ve denetim araclari icin `gugilokan7 != faruki985310` bagimsiz kontrolu uygulanmistir.

## 1. Kourovka 20.52 Palomar v0.4 Paketinde Yakalanan ve Duzeltilen HTTP 404 Hatasi
- `konu3/p14_coi0_audit_20261221/kourovka2052_burnside_palomar_bundle/formalization.yaml` icindeki `sources[0].id` alani `https://github.com/google-deepmind/formal-conjectures/blob/3b372d14798747d5b5d7b949149393f11923604d/FormalConjectures/Kourovka/20_52.lean` adresini gosteriyordu. Canli GitHub API (`HTTP 422`) ve raw URL (`HTTP 404`) ile bu commit SHA'nin `google-deepmind/formal-conjectures` deposunda bulunmadigi saptandi.
- `FormalConjectures/Kourovka/20_52.lean` dosyasinin canli `main` uzerindeki gercek son commit'i (`e8220070c3edde09d4c8f41a1235cbfd60ba6892`, `2026-12-10T04:21:34Z`) ile degistirildi (`HTTP 200` dogrulandi) ve `SHA256SUMS.txt` (`18/18 OK`, `rc=0`) yenilendi.
- `Challenge.lean` icindeki `Kourovka.«20.52».kourovka_20_52.variants.burnside` ifadesinin canli `e8220070c3edde09d4c8f41a1235cbfd60ba6892` dosyasindaki ifadeyle birebir eslestigi (`UPSTREAM_STATEMENT_MATCH: True`), `formalization.schema.json` dogrulamasinin `0` hatayla gectigi ve `scripts/check-lean-sources.py` cikisinin `rc=0` oldugu olculdu.

## 2. Parti 14 Uc Modulun Canli Durumu
| Modul | `SHA256SUMS.txt` | 3-Cekirdek (`palomar_report.json`) | Canli Palomar API (`entries`) | Dis Yayin Uygunlugu |
|---|---|---|---|---|
| `kourovka_20_52_burnside_palomar_module` | `7/7 OK` | `accepted`, `sandboxed=true`, `con-ron=52,826` | `0` kayit | **ACIK** (`kourovka2052_burnside_palomar_bundle` hazir) |
| `smith_number_mcdaniel_palomar_module` | `8/8 OK` | `accepted`, `sandboxed=true`, `con-ron=5,778` | `1` kayit (`PALOMAR-2026-12-04-000053`) | **KAPALI (MUKERRER)** |
| `erdos_131_elrss_palomar_module` | `8/8 OK` | `accepted`, `sandboxed=true`, `con-ron=13,795` | `1` kayit (`PALOMAR-2026-12-13-000011`) | **KAPALI (MUKERRER)** |

Not: `smith_number_mcdaniel_palomar_module/Solution.lean` (`510` satir) `0 sorry`, `0 axiom`, `0 native_decide` icerir; `decide` (`98` kullanim) yalniz sonlu taban-10/kucuk sabit kontrollerindedir.

## 3. 158 Yerel `*_palomar_module` Paketinin Canli Palomar Filo Taramasi
`audit_palomar_fleet_158_20261221.py` ile `formal_conjectures/*_palomar_module` altindaki **158** paketin tamami (`178` benzersiz teorem) canli `https://data.palomar-registry.org/api/v1/results` (`entries` alani; `3,697` sonuc, `2,796` proje, `0` API hatasi) ve yerel kriptografik butunluk kontrollerinden gecirildi:
- **Palomar'da zaten kayitli benzersiz teorem:** `84 / 178` (`%47.2`)
- **Palomar'da kayitsiz benzersiz teorem:** `94 / 178` (`%52.8`)
- **Temiz + 3-cekirdek `accepted` + `SHA256SUMS OK` + Palomar'da `0` kayitli paket:** `74 / 158` (`kourovka_20_52_burnside_palomar_module` dahil)
- **`comparator.json` icinde Palomar v0.4'un reddettigi `external_kernels` alani tasiyan paket:** `150 / 158` (`%94.9`)
- **Birden fazla yerel dizinde tekrarlanan teorem:** `17`
- **Rapor sorunu (`4` paket):** `almost_perfect_numbers_palomar_module` (`judgement=failure`), `dedekind_kisielewicz_palomar_module`, `erdos454_pomerance_palomar_module`, `erdos539_sq_isbigo_palomar_module` (`MISSING_REPORT`).
- **SHA-256 kaymasi (`5` paket):** `erdos368_polya_tendsto_palomar_module`, `erdos670_dim_one_palomar_module`, `erdos856_erdos_upper_palomar_module`, `euler_brick_cuboid_palomar_module`, `wowii_422c_palomar_module`.
