# Indonesia's Laws in Lean 4

[![Lean 4.36.0 Build](https://github.com/Aturio/indonesia-law-lean/actions/workflows/verify.yml/badge.svg)](https://github.com/Aturio/indonesia-law-lean/actions/workflows/verify.yml)

Machine-checked Lean 4.36.0 formal verification of Indonesian legislation, published by [Pasal.id](https://pasal.id).

Interactive research essay: **[https://pasal.id/riset/verifikasi-formal-kuhp](https://pasal.id/riset/verifikasi-formal-kuhp)**

## What this repository currently proves

**Living 2026 Criminal Code (KUHP Nasional):** `UU 1/2023` + `UU 1/2026` (55 Angkas) + 3 Constitutional Court (`MK`) rulings from 2026 (`282/PUU-XXIII/2025`, `27/PUU-XXIV/2026`, `275/PUU-XXIII/2025`).

- **44 verified Lean 4.36.0 theorems** across 3 self-contained modules (`0 sorryAx`, `0` custom axioms)
- **623 active articles** checked (624 enacted in `UU 1/2023` patched deterministically by `UU 1/2026`)
- **669 internal cross-references** and **730 Lampiran III fine-to-prison rows** checked inside the Lean kernel
- **6 SMT-LIB2 Z3 witnesses** under `smt2/`

### Honesty note

On Pasal.id's published KUHP research page, **36 of 45 findings** are backed by these **44 Lean 4.36.0 theorems**, and **9 findings** are verified by direct official-text PDF audit. Formalization checks literal statutory logic and arithmetic. It is non-binding legal research, not legal advice.

## Reproduce in 2 commands

Requires [elan](https://github.com/leanprover/elan) (automatically selects Lean `v4.36.0` from `lean-toolchain`).

```bash
lake build
lake env leanchecker IndonesiaLaw
```

## Modules

| Module | Theorems | Scope |
| --- | ---: | --- |
| `IndonesiaLaw/KUHP/L1Linker.lean` | 5 | Structural graph linker, 51-op `UU 1/2026` patch algebra, `Pasal 622(18)` fix, `Pasal 82` Lampiran III self-reference fault, MK Aug 2026 overlay |
| `IndonesiaLaw/KUHP/L3BukuKesatu.lean` | 10 | General Part rules: `Kategori Denda I-VIII`, `Lampiran III` Rp13B plateau, exact 5-year cliff (`Pasal 75` vs `85`), `Pasal 136` expiry gap, attempts/concursus |
| `IndonesiaLaw/KUHP/L3AuditFindings.lean` | 29 | Cross-code contradictions, sudden cutoffs, upside-down penalties, and `UU 1/2026` repeal collisions (`Pasal 622` ITE online gambling, etc.) |

## Flagship KUHP spotlights

| # | Theorem | Provision | Finding | Pasal.id |
| ---: | --- | --- | --- | --- |
| 1 | `PasalKUHP.Audit.theft_rp500k_and_chicken_cliff` | Pasal 476, 477, 478 & Pasal 183 UU 1/2023 | Steal 1 Rp30,000 chicken: up to 7 years in prison. Steal a Rp500M diamond ring: max 5 years. | [Read](https://pasal.id/peraturan/uu/uu-no-1-tahun-2023#pasal-477) |
| 2 | `PasalKUHP.Audit.ite_622_uu2026_repeal_collision` | Pasal 622 ayat (1) huruf r & ayat (10) (UU 1/2026 hal. 42 & 47) vs UU 1/2024 | Meant to repeal online defamation, a numbering slip in UU 1/2026 repealed Indonesia’s 10-year online gambling penalty in the ITE Law instead. | [Read](https://pasal.id/peraturan/uu/uu-no-1-tahun-2023#pasal-622) |
| 3 | `PasalKUHP.Audit.parole_404_vs_405_non_monotone` | Pasal 72 ayat (1) & Pasal 184 UU 1/2023 | Sentenced to 404 days? Ineligible for Pasal 72 parole. Add 1 day to 405, and parole opens at day 270. | [Read](https://pasal.id/peraturan/uu/uu-no-1-tahun-2023#pasal-72) |
| 4 | `PasalKUHP.Audit.aviation_583_vs_588_empty_plane_death` | Pasal 583, 587, 588 & Pasal 182 UU 1/2023 | Crash a full airliner under Pasal 583(b): max 15 years. Destroy an empty plane parked 23 hours with a partner: up to the death penalty. | [Read](https://pasal.id/peraturan/uu/uu-no-1-tahun-2023#pasal-588) |
| 5 | `PasalKUHP.Audit.explosive_precursors_318_vs_306_inversion` | Pasal 306, 318, 19 & Pasal 21 UU 1/2023 | Make illegal ammunition: up to 15 years in prison. Make explosive powder and bullet slugs without a permit: Rp10M fine only, zero jail. | [Read](https://pasal.id/peraturan/uu/uu-no-1-tahun-2023#pasal-318) |
| 6 | `PasalKUHP.Audit.counterfeit_374_vs_375_spender_gt_maker` | Pasal 374, Pasal 375 & Pasal 378 (UU 1/2026 Angka 36) | Printing counterfeit cash: max 10 years / Rp5B. Spending it: max 15 years / Rp50B (10x fine). | [Read](https://pasal.id/peraturan/uu/uu-no-1-tahun-2023#pasal-375) |

## All 36 Lean-backed findings

| ID | Theorem | Provision | Summary |
| --- | --- | --- | --- |
| `KUHP-SC-478-RP500K-THEFT-CLIFF` | `PasalKUHP.Audit.theft_rp500k_and_chicken_cliff` | [Pasal 476, 477, 478 & Pasal 183 UU 1/2023](https://pasal.id/peraturan/uu/uu-no-1-tahun-2023#pasal-477) | Steal 1 Rp30,000 chicken: up to 7 years in prison. Steal a Rp500M diamond ring: max 5 years. |
| `KUHP-LR-622-ITE-JUDI-ONLINE` | `PasalKUHP.Audit.ite_622_uu2026_repeal_collision` | [Pasal 622 ayat (1) huruf r & ayat (10) (UU 1/2026 hal. 42 & 47) vs UU 1/2024](https://pasal.id/peraturan/uu/uu-no-1-tahun-2023#pasal-622) | Meant to repeal online defamation, a numbering slip in UU 1/2026 repealed Indonesia’s 10-year online gambling penalty in the ITE Law instead. |
| `KUHP-SC-72-PAROLE-404-405` | `PasalKUHP.Audit.parole_404_vs_405_non_monotone` | [Pasal 72 ayat (1) & Pasal 184 UU 1/2023](https://pasal.id/peraturan/uu/uu-no-1-tahun-2023#pasal-72) | Sentenced to 404 days? Ineligible for Pasal 72 parole. Add 1 day to 405, and parole opens at day 270. |
| `KUHP-UD-588-EMPTY-PLANE-DEATH` | `PasalKUHP.Audit.aviation_583_vs_588_empty_plane_death` | [Pasal 583, 587, 588 & Pasal 182 UU 1/2023](https://pasal.id/peraturan/uu/uu-no-1-tahun-2023#pasal-588) | Crash a full airliner under Pasal 583(b): max 15 years. Destroy an empty plane parked 23 hours with a partner: up to the death penalty. |
| `KUHP-UD-318-EXPLOSIVE-PRECURSORS` | `PasalKUHP.Audit.explosive_precursors_318_vs_306_inversion` | [Pasal 306, 318, 19 & Pasal 21 UU 1/2023](https://pasal.id/peraturan/uu/uu-no-1-tahun-2023#pasal-318) | Make illegal ammunition: up to 15 years in prison. Make explosive powder and bullet slugs without a permit: Rp10M fine only, zero jail. |
| `KUHP-UD-374-375-COUNTERFEIT` | `PasalKUHP.Audit.counterfeit_374_vs_375_spender_gt_maker` | [Pasal 374, Pasal 375 & Pasal 378 (UU 1/2026 Angka 36)](https://pasal.id/peraturan/uu/uu-no-1-tahun-2023#pasal-375) | Printing counterfeit cash: max 10 years / Rp5B. Spending it: max 15 years / Rp50B (10x fine). |
| `KUHP-UD-473-UU2026-CHILD-RAPE-FLOOR` | `PasalKUHP.Audit.uu2026_child_rape_floor_inversion` | [Pasal 473 & Pasal 455 (UU 1/2026 Angka 40 & 44)](https://pasal.id/peraturan/uu/uu-no-1-tahun-2023#pasal-473) | After UU 1/2026, violent child rape literally allows a fine alone. Adult rape requires mandatory prison. |
| `KUHP-OM-481-SPOUSAL-PRENUP-IMMUNITY` | `PasalKUHP.Audit.spousal_481_demorgan_contradiction` | [Pasal 481, 484, 490, 510 & Pasal 526 UU 1/2023](https://pasal.id/peraturan/uu/uu-no-1-tahun-2023#pasal-481) | Without a prenup, robbing your spouse is immune across all 5 KUHP property chapters, and a De Morgan 'or' slip in Pasal 481(1) makes paragraphs (1) and (2) collide. |
| `KUHP-GP-411-412-ZINA-ORPHAN-IMMUNITY` | `PasalKUHP.Audit.zina_411_412_orphan_immunity_and_marriage_flip` | [Pasal 411, Pasal 412 & Pasal 151 UU 1/2023](https://pasal.id/peraturan/uu/uu-no-1-tahun-2023#pasal-411) | Two unmarried, childless orphans living independently are 100% immune from the cohabitation law: zero people have legal standing to report them. |
| `KUHP-OD-252-SANTET-VS-REAL-HARM` | `PasalKUHP.Audit.santet_noise_speech_pareto_inversions` | [Pasal 252 vs Pasal 341, Pasal 344 & Pasal 471](https://pasal.id/peraturan/uu/uu-no-1-tahun-2023#pasal-252) | Claiming black-magic powers to cause harm (1.5 years / Rp200M) carries 3x the prison and 20x the fine of leaving a child in danger or selling diseased carrion meat. |
| `KUHP-CT-557-SHIP-OFFICER-EMPTY` | `PasalKUHP.Audit.ship_officer_557_empty_set_contradiction` | [Pasal 175, Pasal 547, Pasal 556 & Pasal 557 UU 1/2023](https://pasal.id/peraturan/uu/uu-no-1-tahun-2023#pasal-557) | Pasal 557 allows a one-third penalty hike for ship officers, yet the Code's own definition excludes serving officers from 2 of its 5 cited articles (Pasal 547 & 556). |
| `KUHP-UD-609-610-NARCOTICS-FINE` | `PasalKUHP.Audit.narcotics_609_vs_610_double_inversion` | [Pasal 609 & Pasal 610 (UU 1/2026 Angka 50–51)](https://pasal.id/peraturan/uu/uu-no-1-tahun-2023#pasal-610) | In the base tier (<= 5g), producing or importing narcotics carries a 4x lower maximum fine than merely possessing them. |
| `KUHP-UD-262-MOB-VIOLENCE-FINE` | `PasalKUHP.Audit.mob_violence_262_fine_inversion` | [Pasal 262 ayat (1)–(5) UU 1/2023](https://pasal.id/peraturan/uu/uu-no-1-tahun-2023#pasal-262) | Mob violence that injures someone or destroys property cuts the maximum fine by 60%. |
| `KUHP-UD-479-NONFATAL-MUGGING-DEATH` | `PasalKUHP.Audit.mugging_479_4_vs_458_3_death_inversion` | [Pasal 479 ayat (4) vs Pasal 458 ayat (3) & Pasal 473 ayat (8)](https://pasal.id/peraturan/uu/uu-no-1-tahun-2023#pasal-479) | A non-fatal two-person night mugging on a public road causing serious injury allows the death penalty, while unpremeditated solo robbery-murder (Pasal 458(3)) does not. |
| `KUHP-UD-295-298-WITNESS-INVERSION` | `PasalKUHP.Audit.witness_295_297_298_inversion` | [Pasal 295–298 (UU 1/2026 Angka 30–32)](https://pasal.id/peraturan/uu/uu-no-1-tahun-2023#pasal-297) | Causing a witness’s family member to lose their job (7 years) carries more prison than violently intimidating the witness (5 years). |
| `KUHP-UD-603-605-CORRUPTION-MIN-FINE` | `PasalKUHP.Audit.corruption_603_vs_605_min_fine_inversion` | [Pasal 603, Pasal 605 & Pasal 607 (UU 1/2026 Angka 48)](https://pasal.id/peraturan/uu/uu-no-1-tahun-2023#pasal-605) | The mandatory minimum fine for small bribery (Rp50M) is 5x higher than for grand state-loss corruption (Rp10M). |
| `KUHP-UD-84-RECIDIVIST-FINE-PRISON` | `PasalKUHP.Audit.recidivist_fine_only_84_inversion` | [Pasal 84 (UU 1/2026 Angka 12) vs Pasal 518](https://pasal.id/peraturan/uu/uu-no-1-tahun-2023#pasal-84) | After UU 1/2026, repeating a minor Rp10M fine-only offense risks 6 months in prison, while repeating a Rp2B fine-only offense carries zero prison. |
| `KUHP-UD-345-346-BLOOD-ORGANS` | `PasalKUHP.Audit.organ_vs_blood_345_346_non_monotone` | [Pasal 345 & Pasal 346 UU 1/2023](https://pasal.id/peraturan/uu/uu-no-1-tahun-2023#pasal-345) | Selling organs is punished harder than commercializing transplants (7 vs 5 years), yet for human blood the hierarchy flips (3 vs 5 years). |
| `KUHP-UD-249-250-SPEECH-ONLINE` | `PasalKUHP.Audit.santet_noise_speech_pareto_inversions` | [Pasal 249 vs Pasal 250 ayat (1) & Pasal 242 vs Pasal 244](https://pasal.id/peraturan/uu/uu-no-1-tahun-2023#pasal-250) | Broadcasting an offer of crime tools online cuts the maximum prison sentence by 25% compared with saying it aloud. |
| `KUHP-SC-75-85-5YR-CLIFF` | `PasalKUHP.L3.exact_5yr_cliff_unique` | [Pasal 75, Pasal 85, Pasal 71 & Pasal 70(2)(a) UU 1/2023](https://pasal.id/peraturan/uu/uu-no-1-tahun-2023#pasal-85) | A one-word split at 5 years traps 54 active articles: embezzling Rp100B qualifies for community service, stealing Rp500,001 does not. |
| `KUHP-SC-82-LAMPIRAN3-13B-PLATEAU` | `PasalKUHP.L3.lampiran_iii_deterrence_plateau_above_13b` | [Pasal 82(2) & Lampiran III UU 1/2026 (730 baris)](https://pasal.id/peraturan/uu/uu-no-1-tahun-2023#pasal-82) | All 730 rows of the fine-to-prison table have zero math errors, then freeze at Rp13B: Rp13B and Rp50B both equal 730 days. |
| `KUHP-SC-487-593-FENCE-CLIFF` | `PasalKUHP.Audit.fence_harsher_than_fraudster_and_kerja_sosial_inversion` | [Pasal 487, Pasal 494, Pasal 521(2) & Pasal 593 UU 1/2023](https://pasal.id/peraturan/uu/uu-no-1-tahun-2023#pasal-593) | Embezzling or defrauding an Rp800,000 item carries zero jail, yet the fence who buys it faces 4 years in prison and a 50x higher fine. |
| `KUHP-SC-337-ANIMAL-7-VS-8-DAYS` | `PasalKUHP.Audit.animal_cruelty_337_day7_vs_day8_cliff` | [Pasal 337 ayat (1)–(2) jo. Pasal 132 & Pasal 136](https://pasal.id/peraturan/uu/uu-no-1-tahun-2023#pasal-337) | Animal sick 7 days vs 8 days: one extra day multiplies the max fine 5x, doubles the expiry deadline, and ties killing the animal. |
| `KUHP-SC-429-AGE-7-AND-14WK` | `PasalKUHP.Audit.age7_14wk_cliffs` | [Pasal 429 vs Pasal 428 & Pasal 463–465 (UU 1/2026 Angka 26)](https://pasal.id/peraturan/uu/uu-no-1-tahun-2023#pasal-429) | Two sharp calendar cliffs: fatal child abandonment caps drop from up to 12 to 7 years on a child’s 7th birthday, and lawful rape abortion flips to 4 years prison one day past 14 weeks. |
| `KUHP-CT-184-BULAN-30-VS-730` | `PasalKUHP.Audit.calendar_bulan_30_vs_lampiran_730_contradiction` | [Pasal 184 vs Lampiran III UU 1/2026 & Pasal 30(1)](https://pasal.id/peraturan/uu/uu-no-1-tahun-2023#pasal-184) | Article 184 defines 1 month as 30 days (24 months = 720 days), yet UU 1/2026 Lampiran III counts 2 years as 730 days. |
| `KUHP-CT-120-CORPORATE-ADAT-DISCOUNT` | `PasalKUHP.Audit.corporate_adat_120_6_vs_7_refusal_discount` | [Pasal 120 ayat (6)–(7) (UU 1/2026 Angka 20)](https://pasal.id/peraturan/uu/uu-no-1-tahun-2023#pasal-120) | New UU 1/2026 loophole: a corporation defaulting on a multi-billion customary obligation drops into Category IV (capped at Rp200M), clashing with unchanged Pasal 120(3). |
| `KUHP-CT-76-77-SUPERVISION-CLASH` | `PasalKUHP.Audit.supervision_76_5_vs_77_deontic_contradiction` | [Pasal 76 ayat (5) vs Pasal 77 (UU 1/2026 Angka 8–9)](https://pasal.id/peraturan/uu/uu-no-1-tahun-2023#pasal-76) | Two adjacent articles rewritten in UU 1/2026 clash directly: Pasal 76(5) exempts minor <= 6-month breaches while Pasal 77 mandates revocation with zero exceptions. |
| `KUHP-GP-136-FINE-ONLY-NO-EXPIRY` | `PasalKUHP.L3.pasal_136_gap_fine_only_above_cat3` | [Pasal 136(1), Pasal 121(2), Pasal 518, 573 & 574](https://pasal.id/peraturan/uu/uu-no-1-tahun-2023#pasal-136) | Three large fine-only crimes (including unlawful ferry tickets) have no expiry deadline at all, plus a 16-to-19-year blank hole. |
| `KUHP-GP-494B-PROFIT-FRAUD-LOOPHOLE` | `PasalKUHP.Audit.profit_fraud_494b_unbounded_value_loophole` | [Pasal 493, Pasal 494 huruf b & Pasal 496 UU 1/2023](https://pasal.id/peraturan/uu/uu-no-1-tahun-2023#pasal-494) | A seller flipping a defective Rp500M item near cost for <= Rp1M profit qualifies for fine-only petty fraud, and Rp10B service fraud caps at 1 year. |
| `KUHP-GP-219-PUBLIC-INTEREST-MISSING` | `PasalKUHP.Audit.pasal_219_public_interest_asymmetry` | [Pasal 218–219 vs Pasal 228–230 UU 1/2023](https://pasal.id/peraturan/uu/uu-no-1-tahun-2023#pasal-219) | Criticizing a foreign president online has a written 'public interest' defense. Criticizing Indonesia’s own President online omits it. |
| `KUHP-GP-132-20X-BUYOUT-AND-91-NOMINEE` | `PasalKUHP.Audit.buyout_132_1e_and_pasal_84_scope` | [Pasal 132(1)(e), Pasal 133(3) & Pasal 91 (UU 1/2026 Angka 14)](https://pasal.id/peraturan/uu/uu-no-1-tahun-2023#pasal-132) | Out-of-court settlement under Pasal 132(1)(e) costs 20x the trial max fine (Rp200M), and 2026’s Pasal 91 restricts general confiscation solely to assets owned by the convict ('milik terpidana'). |
| `KUHP-GP-17-21-MIN-KHUSUS-SILENCE` | `PasalKUHP.L3.attempt_two_thirds_feasible_all_living_min_khusus` | [Pasal 17, Pasal 21, Pasal 612 & 7 Pasal Minimum Khusus (598–605)](https://pasal.id/peraturan/uu/uu-no-1-tahun-2023#pasal-612) | Pasal 612 carves all 7 KUHP mandatory-minimum articles out of the 1/3 attempt reduction, yet Pasal 17/21's silence still hits uncarved-out minimums in external special laws. |
| `KUHP-OM-99-101-DEATH-GRASI-CLOCK` | `PasalKUHP.Audit.death_penalty_99_101_grasi_two_clock_paradox` | [Pasal 99, Pasal 100 & Pasal 101 (UU 1/2026 Angka 16–18)](https://pasal.id/peraturan/uu/uu-no-1-tahun-2023#pasal-101) | Two 10-year death-penalty clocks collide after UU 1/2026: filing clemency early shrinks the execution window, while never filing leaves execution open forever. |
| `KUHP-LR-130-CITES-129-INSTEAD-OF-128` | `PasalKUHP.Audit.pasal_130_129_domain_disjointness` | [Pasal 130 ayat (1) & Pasal 129 UU 1/2023](https://pasal.id/peraturan/uu/uu-no-1-tahun-2023#pasal-130) | Renumbering typo in Pasal 130(1): points to death/life imprisonment (Pasal 129) instead of Pasal 128, and Pasal 129 bars victim restitution. |
| `KUHP-LR-82-MISSING-LAMPIRAN-III` | `PasalKUHP.L1.bill_linter_uu_1_2026_introduces_pasal82_lampiran_fault` | [Pasal 82 ayat (3) & (5) (UU 1/2026 Angka 10)](https://pasal.id/peraturan/uu/uu-no-1-tahun-2023#pasal-82) | UU 1/2026 inserted 'Lampiran III of this Act' into the Criminal Code, even though the Criminal Code has zero appendices. |
| `KUHP-LR-MK-2026-AND-280-TYPO` | `PasalKUHP.L1.living_law_mk_aug_2026_overlay` | [3 Putusan MK 2026, Pasal 280(3) & Pasal 223](https://pasal.id/kuhp?tab=cross-corpus) | Three 2026 Constitutional Court rulings altered active articles, while Pasal 280(3) points to the wrong paragraph and Pasal 223 missed a 2026 fix. |

## Primary legal sources

- `UU 1/2023` (KUHP Nasional): https://pasal.id/peraturan/uu/uu-no-1-tahun-2023
- `UU 1/2026` (UU Penyesuaian Pidana): https://pasal.id/peraturan/uu/uu-no-1-tahun-2026
- `UU 1/2024` (Second Amendment to UU ITE): https://pasal.id/peraturan/uu/uu-no-1-tahun-2024
- `Putusan MK 282/PUU-XXIII/2025`: https://pasal.id/peraturan/putusan-mk/puu-mk-282-2025
- `Putusan MK 27/PUU-XXIV/2026`: https://pasal.id/peraturan/putusan-mk/puu-mk-27-2026
- `Putusan MK 275/PUU-XXIII/2025`: https://pasal.id/peraturan/putusan-mk/puu-mk-275-2025

## License

MIT License. See [LICENSE](LICENSE).
