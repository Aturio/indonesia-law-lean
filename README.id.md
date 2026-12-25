# Mengecek KUHP Indonesia dengan Lean 4

[**English**](README.md) · [Baca artikelnya](https://pasal.id/riset/verifikasi-formal-kuhp) · [Semua 45 temuan](FINDINGS.md) · [Hasil pemeriksaan](https://github.com/Aturio/indonesia-law-lean/actions/workflows/verify.yml)

**Kok bisa orang yang divonis 405 hari bebas lebih dulu daripada yang divonis 404 hari?**

Bayangkan dua orang sudah sama-sama dipenjara 270 hari. Yang divonis 405 hari sudah memenuhi syarat waktu untuk bebas bersyarat menurut [Pasal 72](https://pasal.id/peraturan/uu/uu-no-1-tahun-2023#pasal-72). Yang divonis 404 hari justru tak bisa memenuhi syarat itu.

Kenapa? Yang dihitung adalah dua pertiga dari **lama hukuman dalam vonis**. Hasilnya harus mencapai sembilan bulan. Menurut [Pasal 184](https://pasal.id/peraturan/uu/uu-no-1-tahun-2023#pasal-184), sebulan dihitung 30 hari. Jadi batasnya 270 hari.

| Vonis | Dua pertiga vonis | Sampai 270 hari? |
| --- | --- | --- |
| 404 hari | 269⅓ hari | Tidak |
| 405 hari | 270 hari | Ya |

[Lihat bunyi pasal dan potongan PDF resmi](https://pasal.id/riset/verifikasi-formal-kuhp?finding=KUHP-SC-72-PAROLE-404-405) · [Lihat rumus](https://github.com/Aturio/indonesia-law-lean/blob/daf25dee03db5901ff970279a321c53bc31aa5a5/IndonesiaLaw/KUHP/L3AuditFindings.lean#L57-L65) · [Lihat pembuktian](https://github.com/Aturio/indonesia-law-lean/blob/daf25dee03db5901ff970279a321c53bc31aa5a5/IndonesiaLaw/KUHP/L3AuditFindings.lean#L91-L100)

## Apa yang bisa dicek komputer?

Di [Pasal.id](https://pasal.id), kami menulis ulang sebagian aturan KUHP dalam bentuk rumus dan logika. Lean memeriksa apakah setiap langkah hitungan kami sesuai dengan aturan yang kami tulis. Dalam contoh tadi, Lean bisa mengecek batas 270 hari. Keputusan bebas bersyarat masih bergantung pada keadaan masing-masing orang.

Untuk [temuan soal judi online](https://pasal.id/riset/verifikasi-formal-kuhp?finding=KUHP-LR-622-ITE-JUDI-ONLINE), kami baca dua versi UU ITE. Pada 2016, Pasal 45 ayat (3) mengatur [pencemaran nama baik](https://pasal.id/peraturan/uu/uu-no-19-tahun-2016#pasal-45). Pada 2024, nomor yang sama mengatur [konten judi](https://pasal.id/peraturan/uu/uu-no-1-tahun-2024#pasal-45). Nah, pada 2026, [Pasal 622 KUHP](https://pasal.id/peraturan/uu/uu-no-1-tahun-2023#pasal-622) mencabut ayat dengan nomor itu. Kami masukkan arti ayat itu di setiap versi ke Lean, lalu [cek sanksi mana yang ikut tercabut](https://github.com/Aturio/indonesia-law-lean/blob/daf25dee03db5901ff970279a321c53bc31aa5a5/IndonesiaLaw/KUHP/L3AuditFindings.lean#L457-L485). Maksud pembuat undang-undang tak bisa disimpulkan dari hitungan ini.

## Apa saja yang kami cek di KUHP?

Di sini kamu bisa melihat bukti untuk [45 temuan](FINDINGS.md) dari riset kami tentang KUHP (UU 1/2023 setelah perubahan lewat UU 1/2026). Kami juga mengutip undang-undang lain dan putusan pengadilan kalau itu membantu menjelaskan temuan di KUHP.

- **36 temuan** punya hitungan atau aturan yang kami cek dengan Lean. Ada **44 pembuktian**. Satu pembuktian bisa dipakai di beberapa temuan atau hanya menjawab sebagian dari satu temuan.
- **9 temuan** lainnya kami cek langsung di naskah resmi. [Daftar lengkap](FINDINGS.md) menunjukkan bukti untuk tiap temuan.
- Setelah perubahan lewat UU 1/2026, kami menghitung [**623 pasal**](https://github.com/Aturio/indonesia-law-lean/blob/daf25dee03db5901ff970279a321c53bc31aa5a5/IndonesiaLaw/KUHP/L1Linker.lean#L2270-L2280) dan mengecek **669 rujukan** di dalam KUHP, termasuk rujukan ke ayat lain dalam pasal yang sama. Lalu kami telusuri [dampak tiga putusan Mahkamah Konstitusi](https://github.com/Aturio/indonesia-law-lean/blob/daf25dee03db5901ff970279a321c53bc31aa5a5/IndonesiaLaw/KUHP/L1Linker.lean#L2290-L2302).
- Secara terpisah, kami pakai Python untuk mengecek **730 baris** tabel yang mengubah denda tak terbayar jadi lama penjara. Di sini ada [rumus Lean](https://github.com/Aturio/indonesia-law-lean/blob/daf25dee03db5901ff970279a321c53bc31aa5a5/IndonesiaLaw/KUHP/L3BukuKesatu.lean#L31-L44) beserta [contoh dan batas hasil hitungannya](https://github.com/Aturio/indonesia-law-lean/blob/daf25dee03db5901ff970279a321c53bc31aa5a5/IndonesiaLaw/KUHP/L3BukuKesatu.lean#L101-L123). Kode Python dan data tabelnya belum disertakan.

## Coba sendiri

Pasang [elan](https://github.com/leanprover/elan). Proyek ini memakai Lean 4.36.0.

```sh
git clone https://github.com/Aturio/indonesia-law-lean.git
cd indonesia-law-lean
lake build
lake env leanchecker IndonesiaLaw
```

Dari folder yang sama, coba masukkan dua vonis tadi. Hasilnya `false` untuk 404 hari dan `true` untuk 405 hari.

```sh
lake env lean --stdin <<'LEAN'
import IndonesiaLaw
#eval PasalKUHP.Audit.paroleEligible 404
#eval PasalKUHP.Audit.paroleEligible 405
LEAN
```

| Kode | Yang diperiksa | Jumlah pembuktian |
| --- | --- | ---: |
| [Rujukan pasal](IndonesiaLaw/KUHP/L1Linker.lean) | Perubahan pasal, rujukan yang putus dan dampak putusan MK | 5 |
| [Aturan umum](IndonesiaLaw/KUHP/L3BukuKesatu.lean) | Denda, tenggat waktu dan batas hukuman | 10 |
| [Contoh kasus](IndonesiaLaw/KUHP/L3AuditFindings.lean) | Perbandingan seperti dua vonis tadi | 29 |

Ada juga [enam pemeriksaan dengan Z3](smt2/) yang bisa dijalankan terpisah. Lihat [langkah pemeriksaan di GitHub](.github/workflows/verify.yml) untuk detail teknis.

## Sumber untuk temuan KUHP

[UU 1/2023](https://pasal.id/peraturan/uu/uu-no-1-tahun-2023) · [UU 1/2026](https://pasal.id/peraturan/uu/uu-no-1-tahun-2026) · [UU ITE, 2024](https://pasal.id/peraturan/uu/uu-no-1-tahun-2024)

[MK 282/PUU-XXIII/2025](https://pasal.id/peraturan/putusan-mk/puu-mk-282-2025) · [MK 27/PUU-XXIV/2026](https://pasal.id/peraturan/putusan-mk/puu-mk-27-2026) · [MK 275/PUU-XXIII/2025](https://pasal.id/peraturan/putusan-mk/puu-mk-275-2025)

Menemukan kesalahan? [Beri tahu kami di GitHub](https://github.com/Aturio/indonesia-law-lean/issues). Cantumkan nomor temuan, pasal dan bagian yang perlu diperbaiki.

Riset [Pasal.id](https://pasal.id) · [Lisensi MIT](LICENSE)

Contoh di atas mengikuti cara kami membaca aturan. Untuk nasihat hukum tentang kasus tertentu, konsultasikan dengan advokat.
