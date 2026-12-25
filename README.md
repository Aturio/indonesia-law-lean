# Indonesia’s Criminal Code (KUHP) in Lean 4

[**Bahasa Indonesia**](README.id.md) · [Read the article](https://pasal.id/en/riset/verifikasi-formal-kuhp) · [All 45 findings](FINDINGS.md) · [Build status](https://github.com/Aturio/indonesia-law-lean/actions/workflows/verify.yml)

**Could a 405-day prison sentence let you out sooner than a 404-day sentence?**

Imagine two people who have each served 270 days. One was sentenced to 404 days and the other to 405. Only the person with the longer sentence clears the time requirement for parole under [Article 72](https://pasal.id/peraturan/uu/uu-no-1-tahun-2023#pasal-72).

Why? Two thirds of the **original sentence** must amount to at least nine months. [Article 184](https://pasal.id/peraturan/uu/uu-no-1-tahun-2023#pasal-184) counts a month as 30 days. That puts the cutoff at 270 days.

| Sentence | Two thirds | Meets the cutoff? |
| --- | --- | --- |
| 404 days | 269⅓ days | No |
| 405 days | 270 days | Yes |

[Read the law and see the signed pages](https://pasal.id/en/riset/verifikasi-formal-kuhp?finding=KUHP-SC-72-PAROLE-404-405) · [Inspect the rule](https://github.com/Aturio/indonesia-law-lean/blob/daf25dee03db5901ff970279a321c53bc31aa5a5/IndonesiaLaw/KUHP/L3AuditFindings.lean#L57-L65) · [Check the proof](https://github.com/Aturio/indonesia-law-lean/blob/daf25dee03db5901ff970279a321c53bc31aa5a5/IndonesiaLaw/KUHP/L3AuditFindings.lean#L91-L100)

## What can a computer check?

At [Pasal.id](https://pasal.id), we translated parts of Indonesia’s Criminal Code (KUHP) into rules a computer can check. Lean verifies each step from those rules to a conclusion. For parole, that means checking who meets the time requirement. Whether someone goes home on day 270 depends on the rest of their case.

[Online gambling](https://pasal.id/en/riset/verifikasi-formal-kuhp?finding=KUHP-LR-622-ITE-JUDI-ONLINE) shows why we read different versions of the same law. Article 45(3) of the Electronic Information and Transactions Law covered [defamation in 2016](https://pasal.id/peraturan/uu/uu-no-19-tahun-2016#pasal-45) and [gambling content in 2024](https://pasal.id/peraturan/uu/uu-no-1-tahun-2024#pasal-45). In 2026, [Article 622](https://pasal.id/peraturan/uu/uu-no-1-tahun-2023#pasal-622) repealed the provision at that number. We gave Lean the meaning of that paragraph in each version. [Lean checks which penalty the repeal removes in our model](https://github.com/Aturio/indonesia-law-lean/blob/daf25dee03db5901ff970279a321c53bc31aa5a5/IndonesiaLaw/KUHP/L3AuditFindings.lean#L457-L485). The proof cannot tell us what lawmakers intended.

## What did we check in the KUHP?

This repository covers the [45 findings](FINDINGS.md) from our study of the KUHP (Law 1/2023 as amended by Law 1/2026). We cite other laws and court rulings where they help explain a KUHP finding.

- **36 findings** include a calculation or rule checked in Lean. The repository contains **44 proofs**. A proof can support several findings or just one part of a finding.
- For the **other 9 findings**, we checked the official texts directly. The [index](FINDINGS.md) shows the evidence for each finding.
- After applying Law 1/2026, we counted [**623 articles**](https://github.com/Aturio/indonesia-law-lean/blob/daf25dee03db5901ff970279a321c53bc31aa5a5/IndonesiaLaw/KUHP/L1Linker.lean#L2270-L2280) and checked **669 internal references**, including references within a single article. We then examined the [effects of three Constitutional Court rulings](https://github.com/Aturio/indonesia-law-lean/blob/daf25dee03db5901ff970279a321c53bc31aa5a5/IndonesiaLaw/KUHP/L1Linker.lean#L2290-L2302).
- We separately used Python to check **730 rows** of the table that converts unpaid fines into prison time. This repository includes the [Lean formula](https://github.com/Aturio/indonesia-law-lean/blob/daf25dee03db5901ff970279a321c53bc31aa5a5/IndonesiaLaw/KUHP/L3BukuKesatu.lean#L31-L44) along with [worked examples and bounds](https://github.com/Aturio/indonesia-law-lean/blob/daf25dee03db5901ff970279a321c53bc31aa5a5/IndonesiaLaw/KUHP/L3BukuKesatu.lean#L101-L123). The Python script and source table are outside this repository.

## Run the checks

Install [elan](https://github.com/leanprover/elan). The project selects Lean 4.36.0.

```sh
git clone https://github.com/Aturio/indonesia-law-lean.git
cd indonesia-law-lean
lake build
lake env leanchecker IndonesiaLaw
```

To try the parole example, run this in the same directory. Expect `false` for 404 and `true` for 405.

```sh
lake env lean --stdin <<'LEAN'
import IndonesiaLaw
#eval PasalKUHP.Audit.paroleEligible 404
#eval PasalKUHP.Audit.paroleEligible 405
LEAN
```

| Source | What it checks | Proofs |
| --- | --- | ---: |
| [Article references](IndonesiaLaw/KUHP/L1Linker.lean) | Amendments, missing targets and court rulings | 5 |
| [General rules](IndonesiaLaw/KUHP/L3BukuKesatu.lean) | Fines, time limits and sentencing thresholds | 10 |
| [Individual cases](IndonesiaLaw/KUHP/L3AuditFindings.lean) | Comparisons such as the parole example | 29 |

The [six optional Z3 checks](smt2/) run separately from Lean. See the [verification workflow](.github/workflows/verify.yml) for the build and kernel checks.

## Sources for the KUHP findings

[UU 1/2023](https://pasal.id/peraturan/uu/uu-no-1-tahun-2023) · [UU 1/2026](https://pasal.id/peraturan/uu/uu-no-1-tahun-2026) · [UU ITE, 2024](https://pasal.id/peraturan/uu/uu-no-1-tahun-2024)

[MK 282/PUU-XXIII/2025](https://pasal.id/peraturan/putusan-mk/puu-mk-282-2025) · [MK 27/PUU-XXIV/2026](https://pasal.id/peraturan/putusan-mk/puu-mk-27-2026) · [MK 275/PUU-XXIII/2025](https://pasal.id/peraturan/putusan-mk/puu-mk-275-2025)

Spot a problem? [Open an issue](https://github.com/Aturio/indonesia-law-lean/issues) with the finding number, the provision and the wording or calculation you would change.

Research by [Pasal.id](https://pasal.id) · [MIT license](LICENSE)

The examples reflect our reading of the law. For advice on a specific case, consult a qualified lawyer.
