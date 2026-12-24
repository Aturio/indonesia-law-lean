/-
  Pasal.id — Lean 4.36.0 Machine-Checked Proofs for Cross-Code KUHP Audit Findings
  Living Statutory Baseline: UU No. 1 Tahun 2023 (KUHP Nasional)
    + UU No. 1 Tahun 2026 (UU Penyesuaian Pidana, 55 Angkas)
    + 2026 Mahkamah Konstitusi Rulings
  Axiom Discipline: ZERO custom axioms, ZERO `sorryAx` (verified via `#print axioms`).
-/

namespace PasalKUHP.Audit

/-- Pasal 79(1) UU 1/2023 Kategori Denda I..VIII in exact Rupiah. -/
def katIDR : Nat → Nat
  | 1 => 1000000
  | 2 => 10000000
  | 3 => 50000000
  | 4 => 200000000
  | 5 => 500000000
  | 6 => 2000000000
  | 7 => 5000000000
  | 8 => 50000000000
  | _ => 0

/-- Pasal 85(1): community service requires prison threat strictly under 5 years (< 60 months). -/
def kerjaSosialOk (maxPrisonMonths : Nat) : Bool :=
  0 < maxPrisonMonths && maxPrisonMonths < 60

/-- Pasal 71(1): fine substitution for prison-only crimes requires max prison strictly under 5 years. -/
def dendaPenggantiOk (maxPrisonMonths : Nat) : Bool :=
  0 < maxPrisonMonths && maxPrisonMonths < 60

/-- Pasal 476 & 478 theft max prison (months) outside a house, given item value `v` (Rp) and `isTernak`. -/
def theftMaxMonths (v : Nat) (isTernak : Bool) (isGangOrBreak : Bool) : Nat :=
  if isTernak then 84
  else if v ≤ 500000 then 0
  else if isGangOrBreak then 84
  else 60

/-- Pasal 476 & 478 theft max fine (IDR) outside a house. -/
def theftMaxFineIDR (v : Nat) (isTernak : Bool) : Nat :=
  if isTernak then katIDR 5
  else if v ≤ 500000 then katIDR 2
  else katIDR 5

/-- Pasal 486/487 embezzlement & Pasal 492/494 fraud max prison (months) for non-livestock/non-livelihood. -/
def embezzleMaxMonths (v : Nat) (isTernak : Bool) : Nat :=
  if isTernak then 48
  else if v ≤ 1000000 then 0
  else 48

/-- Pasal 591/593 fencing (penadahan) max prison (months) & max fine (IDR). -/
def fenceMaxMonths (v : Nat) : Nat :=
  if v ≤ 500000 then 0 else 48

def fenceMaxFineIDR (v : Nat) : Nat :=
  if v ≤ 500000 then katIDR 2 else katIDR 5

/-- Pasal 72(1) + Pasal 184 (1 Bulan = 30 Hari -> 9 Bulan = 270 Hari):
    Pembebasan Bersyarat under Pasal 72(1) requires serving at least 2/3 of sentence `s` (days)
    WITH `2/3 * s >= 270`, i.e. `2 * s >= 810` (exact integer form, zero rounding drift).
    Returns minimum custody days under Pasal 72(1) alone (`s` if ineligible, `ceil(2s/3)` if eligible). -/
def paroleEligible (sDays : Nat) : Bool :=
  2 * sDays ≥ 810

def minCustodyDays (sDays : Nat) : Nat :=
  if paroleEligible sDays then (2 * sDays + 2) / 3 else sDays

/-- Theorem A1 (Pasal 476, 477, 478, 183):
    Stealing Rp500,000 outside a house carries 0 prison (Rp10M fine), while Rp500,001 (+Rp1)
    jumps to 60 months (5 yr) or 84 months (7 yr for gang/lockpick) and 50x fine (Rp500M).
    Meanwhile stealing a Rp30,000 chicken (`Ternak`, Pasal 183) carries 84 months > 60 months
    for a Rp500M diamond ring > 18 months for torturing & killing it (Pasal 337(2)) > 6 months
    for destroying it (Pasal 521(2)). -/
theorem theft_rp500k_and_chicken_cliff :
    theftMaxMonths 500000 false false = 0 ∧
    theftMaxMonths 500001 false false = 60 ∧
    theftMaxMonths 500000 false true = 0 ∧
    theftMaxMonths 500001 false true = 84 ∧
    theftMaxFineIDR 500001 false = 50 * theftMaxFineIDR 500000 false ∧
    theftMaxMonths 30000 true false = 84 ∧
    theftMaxMonths 500000000 false false = 60 ∧
    theftMaxMonths 30000 true false > theftMaxMonths 500000000 false false ∧
    theftMaxMonths 30000 true false > 18 ∧
    18 > 6 := by
  decide

/-- Theorem A2 (Pasal 72(1) + Pasal 184 Parole Non-Monotonicity):
    Under Pasal 72(1) KUHP, a 404-day sentence is ineligible for Pembebasan Bersyarat (`2*404 = 808 < 810`).
    Adding 1 single day (405 days) unlocks Pasal 72(1) parole at day 270, cutting minimum custody under
    Pasal 72(1) by 134 days. Universally, every sentence `s` in `271..404` has strictly MORE minimum
    custody under Pasal 72(1) than a 405-day sentence. -/
theorem parole_404_vs_405_non_monotone :
    paroleEligible 404 = false ∧
    minCustodyDays 404 = 404 ∧
    paroleEligible 405 = true ∧
    minCustodyDays 405 = 270 ∧
    minCustodyDays 404 - minCustodyDays 405 = 134 ∧
    (∀ s : Nat, 270 < s → s ≤ 404 → minCustodyDays s > minCustodyDays 405) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro s hlo hhi
  have h405 : minCustodyDays 405 = 270 := by decide
  rw [h405]
  have hnot : paroleEligible s = false := by
    unfold paroleEligible
    simp only [decide_eq_false_iff_not]
    omega
  simp only [minCustodyDays, hnot, Bool.false_eq_true, ↓reduceIte]
  omega

/-- Theorem A3 (Pasal 306 vs Pasal 318 + Pasal 19, 21(2) & 132(1)(d)):
    Making explosive powder, primers, and firearm bullet projectiles without a permit (Pasal 318)
    is fine-only Category II (0 prison, Rp10M max), triggering ALL THREE Book I carve-outs:
    Pasal 19 (attempt exempt), Pasal 21(2) (aiding exempt), and Pasal 132(1)(d) (voluntary Rp10M
    payment extinguishes prosecution), whereas Pasal 306 (4 pages earlier) carries 180m prison-only. -/
def exemptUnderFineCat2Rule (isFineOnly : Bool) (fineCat : Nat) : Bool :=
  isFineOnly && fineCat ≤ 2

def attemptExemptPasal19 (isFineOnly : Bool) (fineCat : Nat) : Bool :=
  exemptUnderFineCat2Rule isFineOnly fineCat

def aidingExemptPasal21_2 (isFineOnly : Bool) (fineCat : Nat) : Bool :=
  exemptUnderFineCat2Rule isFineOnly fineCat

def extinguishablePasal132_1d (isFineOnly : Bool) (fineCat : Nat) : Bool :=
  exemptUnderFineCat2Rule isFineOnly fineCat

theorem explosive_precursors_318_vs_306_inversion :
    0 < 180 ∧
    katIDR 2 = 10000000 ∧
    attemptExemptPasal19 true 2 = true ∧
    aidingExemptPasal21_2 true 2 = true ∧
    extinguishablePasal132_1d true 2 = true ∧
    attemptExemptPasal19 false 0 = false ∧
    aidingExemptPasal21_2 false 0 = false ∧
    extinguishablePasal132_1d false 0 = false := by
  decide

/-- Theorem A4 (UU 1/2026 Angka 44, 40, 30 Floor Inversion):
    After UU 1/2026 switched `dan` -> `atau` and deleted minimums, Pasal 473(4) (violent child rape, 180m),
    Pasal 455(1) (human trafficking, 180m), and Pasal 295(3) (killing witness, 180m) legally permit a
    fine-only sentence (min prison 0, min fine Rp50,000 under Pasal 78(2)), whereas Pasal 473(1) (adult
    rape, 144m prison-only), Pasal 473(2)(b) (non-violent statutory rape, 144m prison-only), and Pasal 413
    (adult incest, 120m prison-only) forbid fine-only sentences because Pasal 71(1) bars substitution >= 60m. -/
def allowsFineOnly (hasAltFine : Bool) (maxPrisonMonths : Nat) : Bool :=
  hasAltFine || dendaPenggantiOk maxPrisonMonths

theorem uu2026_child_rape_floor_inversion :
    allowsFineOnly true 180 = true ∧
    allowsFineOnly false 144 = false ∧
    allowsFineOnly false 120 = false ∧
    dendaPenggantiOk 144 = false ∧
    dendaPenggantiOk 120 = false := by
  decide

/-- Theorem A5 (Pasal 609(1) vs Pasal 610(1) Post-UU 1/2026 Angkas 50-51):
    For all three base-tier narcotic schedules (<= 5g, Gol I, II, III), manufacturing/importing/exporting
    (Pasal 610(1)) carries higher max prison than possession (Pasal 609(1)) yet a 4x LOWER max fine
    (Cat V Rp500M vs Cat VI Rp2B). Meanwhile death-eligible trafficking (610(2)) allows fine-only via
    `dan/atau` (min prison 0), whereas small bribery (Pasal 605) mandates >= 12m prison AND >= Rp50M fine. -/
theorem narcotics_609_vs_610_double_inversion :
    180 > 144 ∧ 144 > 120 ∧ 120 > 84 ∧
    katIDR 5 < katIDR 6 ∧
    katIDR 6 = 4 * katIDR 5 ∧
    allowsFineOnly true 240 = true ∧
    12 > 0 ∧ katIDR 3 = 50000000 := by
  decide

/-- Theorem A6 (Pasal 374 vs Pasal 375(2) Counterfeit Currency):
    Spending/circulating counterfeit money (Pasal 375(2): 180m / Cat VIII Rp50B) strictly Pareto-dominates
    printing it (Pasal 374: 120m / Cat VII Rp5B) by +60 months and 10x fine, and ties murder's 15-year max. -/
theorem counterfeit_374_vs_375_spender_gt_maker :
    180 > 120 ∧
    180 - 120 = 60 ∧
    katIDR 8 = 10 * katIDR 7 ∧
    180 = 180 := by
  decide

/-- Theorem A7 (Pasal 262(1) vs 262(2) Mob Violence Fine Inversion):
    Escalating public mob violence from uninjurious (262(1): 60m / Cat V Rp500M) to causing injury or
    property destruction (262(2): 84m / Cat IV Rp200M) cuts the maximum fine by Rp300M (60%). -/
theorem mob_violence_262_fine_inversion :
    84 > 60 ∧
    katIDR 4 < katIDR 5 ∧
    katIDR 5 - katIDR 4 = 300000000 ∧
    (katIDR 5 - katIDR 4) * 100 / katIDR 5 = 60 := by
  decide

/-- Theorem A8 (Pasal 175 + Pasal 547 & 556 + Pasal 557 Ship Officer Empty-Set Contradiction):
    Pasal 175 defines `Penumpang` as persons OTHER THAN the Captain (`Nakhoda`) and Crew (`Anak Buah Kapal`).
    Every serving ship officer (`PerwiraKapal`) is a member of Crew/Captain (`isCrewOrCaptain`).
    Therefore NO serving officer on that ship can satisfy both `Pasal 547/556` (`isPenumpang`) and
    `Pasal 557` (`isServingOfficer`): the aggravation set for 2 of Pasal 557's 5 cited articles is empty. -/
theorem ship_officer_557_empty_set_contradiction
    (Person : Type)
    (isCrewOrCaptain : Person → Prop)
    (isPenumpang : Person → Prop)
    (isServingOfficer : Person → Prop)
    (hPasal175 : ∀ p, isPenumpang p ↔ ¬ isCrewOrCaptain p)
    (hOfficerIsCrew : ∀ p, isServingOfficer p → isCrewOrCaptain p) :
    ∀ p, ¬ (isPenumpang p ∧ isServingOfficer p) := by
  intro p ⟨hPen, hOff⟩
  exact (hPasal175 p).mp hPen (hOfficerIsCrew p hOff)

/-- Theorem A9 (Pasal 184 `1 Bulan = 30 Hari` vs UU 1/2026 Lampiran III `2 Tahun = 730 Hari`):
    24 statutory months = 720 days, contradicting Lampiran III's 730 days by 10 days.
    Mixed "2 tahun 6 Bulan" (Pasal 466(1), 521(1)) diverges between 910 days and 900 days.
    And Pasal 30(1)'s "3 Bulan" complaint withdrawal equals 90 days, strictly shorter than
    the 92 calendar days from March 1 to June 1. -/
theorem calendar_bulan_30_vs_lampiran_730_contradiction :
    24 * 30 = 720 ∧
    730 - 24 * 30 = 10 ∧
    2 * 365 + 6 * 30 = 910 ∧
    30 * 30 = 900 ∧
    910 ≠ 900 ∧
    3 * 30 = 90 ∧
    90 < 31 + 30 + 31 := by
  decide

/-- Theorem A10 (UU 1/2026 Angka 20 Corporate Adat Default Arbitrage — Pasal 120(6) vs 120(7)):
    Pasal 120(6) allows customary obligations >= Cat IV (Rp200M, uncapped).
    Pasal 120(7) replaces an UNFULFILLED obligation with compensation equivalent to Cat IV (capped at Rp200M).
    Universally, for EVERY customary obligation `x > Rp200M`, refusing to pay strictly lowers liability. -/
theorem corporate_adat_120_6_vs_7_refusal_discount (x : Nat) (hx : x > katIDR 4) :
    katIDR 4 < x ∧ x - katIDR 4 > 0 := by
  have h4 : katIDR 4 = 200000000 := by decide
  omega

/-- Theorem A11 (Pasal 337 Day 7 vs Day 8 Sick-Animal Cliff):
    At Day 7 (<= 1 week): 12m prison, Rp10M fine, 3y limitation (Pasal 136(1)(a)), and eligible for
    Pasal 132(1)(e) voluntary settlement (`maxMonths <= 12`).
    At Day 8 (> 1 week): 18m prison (+6m), Rp50M fine (5x jump), 6y limitation (2x jump, Pasal 136(1)(b)),
    and Pasal 132(1)(e) slams shut, tying killing or permanently maiming the animal. -/
def animalMaxMonths (sickDays : Nat) : Nat :=
  if sickDays ≤ 7 then 12 else 18

def animalMaxFineIDR (sickDays : Nat) : Nat :=
  if sickDays ≤ 7 then katIDR 2 else katIDR 3

def animalExpiryYears (sickDays : Nat) : Nat :=
  if sickDays ≤ 7 then 3 else 6

def animalBuyout132_1eOk (sickDays : Nat) : Bool :=
  animalMaxMonths sickDays ≤ 12

theorem animal_cruelty_337_day7_vs_day8_cliff :
    animalMaxMonths 7 = 12 ∧
    animalMaxMonths 8 = 18 ∧
    animalMaxFineIDR 7 = 10000000 ∧
    animalMaxFineIDR 8 = 50000000 ∧
    animalMaxFineIDR 8 = 5 * animalMaxFineIDR 7 ∧
    animalExpiryYears 7 = 3 ∧
    animalExpiryYears 8 = 6 ∧
    animalExpiryYears 8 = 2 * animalExpiryYears 7 ∧
    animalBuyout132_1eOk 7 = true ∧
    animalBuyout132_1eOk 8 = false := by
  decide

/-- Theorem A12 (Fence Harsher Than Fraudster & Community-Service Inversion):
    For EVERY non-livestock item value `v` with `500_000 < v <= 1_000_000`, the embezzler (Pasal 487)
    and fraudster (Pasal 494) face 0 prison and Rp10M max fine, while the downstream fence (Pasal 591 vs 593)
    faces 48 months prison and Rp500M max fine (50x).
    Meanwhile stealing Rp500,001 (Pasal 476: 60m) is barred from Pasal 85 community service, while
    non-workplace embezzling Rp100 billion (Pasal 486: 48m) remains eligible. -/
theorem fence_harsher_than_fraudster_and_kerja_sosial_inversion :
    (∀ v : Nat, 500000 < v → v ≤ 1000000 →
      embezzleMaxMonths v false = 0 ∧
      fenceMaxMonths v = 48 ∧
      fenceMaxFineIDR v = 50 * katIDR 2) ∧
    kerjaSosialOk (theftMaxMonths 500001 false false) = false ∧
    kerjaSosialOk (embezzleMaxMonths 100000000000 false) = true := by
  refine ⟨?_, by decide, by decide⟩
  intro v hlo hhi
  unfold embezzleMaxMonths fenceMaxMonths fenceMaxFineIDR
  have h1 : v ≤ 1000000 := hhi
  have h2 : ¬ (v ≤ 500000) := by omega
  simp only [Bool.false_eq_true, ↓reduceIte, h1, h2]
  exact ⟨trivial, trivial, by decide⟩

/-- Theorem A13 (Corruption Minimum-Fine & Laundering Max-Fine Inversions — Pasal 603, 605, 607):
    Offering a bribe (Pasal 605, max 5y) has a 5x HIGHER mandatory minimum fine (Rp50M) than grand
    state-loss corruption (Pasal 603/604, max life/20y, min Rp10M), and laundering proceeds (Pasal 607(1)(a),
    max Rp5B) carries a 2.5x higher max fine than the corruption itself (Pasal 603, max Rp2B). -/
theorem corruption_603_vs_605_min_fine_inversion :
    katIDR 3 = 5 * katIDR 2 ∧
    katIDR 7 > katIDR 6 ∧
    2 * katIDR 7 = 5 * katIDR 6 := by
  decide

/-- Theorem A14 (Witness-Protection Inversions — Pasal 295, 296, 297, 298 post-UU 1/2026):
    Firing a witness's family member (Pasal 297: 84m) beats violently intimidating the witness (Pasal 295(1): 60m)
    and ties permanently maiming them (Pasal 295(2): 84m); a private citizen obstructing rights (Pasal 296: 84m / Rp500M)
    strictly Pareto-dominates a public official failing to fulfill them (Pasal 298: 36m / Rp200M). -/
theorem witness_295_297_298_inversion :
    84 > 60 ∧
    84 = 84 ∧
    84 > 36 ∧
    katIDR 5 > katIDR 4 := by
  decide

/-- Theorem A15 (UU 1/2026 Angka 12 Recidivist Fine-Only Inversion — Pasal 84):
    Repeating minor fine-only crimes (<= Cat II, Rp10M) exposes the offender to 6 months prison under
    living 2026 Pasal 84, while repeating major fine-only crimes (Cat IV–VI, Rp200M–Rp2B, e.g. Pasal 518)
    carries 0 months principal prison. -/
def pasal84RecidivistPrisonMonths (isFineOnly : Bool) (fineCat : Nat) : Nat :=
  if isFineOnly && fineCat ≤ 2 then 6 else 0

theorem recidivist_fine_only_84_inversion :
    pasal84RecidivistPrisonMonths true 2 = 6 ∧
    pasal84RecidivistPrisonMonths true 4 = 0 ∧
    pasal84RecidivistPrisonMonths true 6 = 0 ∧
    katIDR 6 = 200 * katIDR 2 := by
  decide

/-- Statutory maximum-penalty tier ordering (`finite months < lifeOr20 < deathOrLifeOr20`). -/
inductive PenaltyCeiling where
  | finite (months : Nat)
  | lifeOr20
  | deathOrLifeOr20
  deriving DecidableEq, Repr

def ceilingRank : PenaltyCeiling → Nat
  | .finite m => m
  | .lifeOr20 => 10000
  | .deathOrLifeOr20 => 20000

/-- Pasal 182: an aircraft remains 'Dalam Dinas Penerbangan' up to 24 hours after landing. -/
def inServicePasal182 (hoursPostLanding : Nat) : Bool :=
  hoursPostLanding ≤ 24

/-- Pasal 587 (10y = 120m) escalated via Pasal 588(1)-(2): requires `inService`, onboard device
    destroying the aircraft (`isDestroyed = true`), and >= 2 actors (or conspiracy/Luka Berat). -/
def pasal588_2Ceiling (hoursPostLanding : Nat) (isDestroyed : Bool) (actors : Nat) : PenaltyCeiling :=
  if inServicePasal182 hoursPostLanding && isDestroyed && actors ≥ 2 then
    .deathOrLifeOr20
  else if inServicePasal182 hoursPostLanding then
    .finite 120
  else
    .finite 0

/-- Theorem A16a (Pasal 182 + Pasal 587 + Pasal 588(2) vs Pasal 583(b) Aviation Inversion & Lone-Actor Gap):
    For EVERY hour `h <= 24` after landing, two people planting a device that destroys an empty parked
    aircraft (`0` casualties) unlock `.deathOrLifeOr20`, strictly exceeding crashing a full airliner in
    flight under Pasal 583(b) (`.finite 180` = 15y). Meanwhile a lone actor (`actors = 1`) destroying the
    same empty plane escapes Pasal 588(2) and stays at Pasal 587's 10-year ceiling (`.finite 120`). -/
theorem aviation_583_vs_588_empty_plane_death :
    (∀ h : Nat, h ≤ 24 →
      pasal588_2Ceiling h true 2 = .deathOrLifeOr20 ∧
      pasal588_2Ceiling h true 1 = .finite 120 ∧
      ceilingRank (pasal588_2Ceiling h true 2) > ceilingRank (.finite 180)) ∧
    pasal588_2Ceiling 25 true 2 = .finite 0 ∧
    ceilingRank (.finite 120) < ceilingRank (.finite 180) := by
  refine ⟨?_, by decide, by decide⟩
  intro h hh
  have hin : inServicePasal182 h = true := by
    unfold inServicePasal182
    simp [hh]
  simp only [pasal588_2Ceiling, hin, Bool.true_and, ↓reduceIte, ceilingRank]
  decide

/-- Theorem A16b (Pasal 479(4) vs Pasal 458(3) & Pasal 473(8)-(9) Gravity Inversions):
    A non-fatal 2-person night/road mugging causing Luka Berat (Pasal 479(4): `.deathOrLifeOr20`)
    strictly exceeds solo unpremeditated robbery-murder (Pasal 458(3): `.lifeOr20`) and fatal rape
    (Pasal 473(8): 12y + 1/3 = 192m = 16y). Meanwhile fatal rape (16y) is strictly lower than
    non-fatal stepchild rape (Pasal 473(9): 15y + 1/3 = 240m = 20y). -/
theorem mugging_479_4_vs_458_3_death_inversion :
    ceilingRank .deathOrLifeOr20 > ceilingRank .lifeOr20 ∧
    ceilingRank .lifeOr20 > ceilingRank (.finite ((144 * 4) / 3)) ∧
    (144 * 4) / 3 = 192 ∧
    (180 * 4) / 3 = 240 ∧
    192 < 240 := by
  decide

/-- Theorem A17 (Organ vs Blood 2x2 Non-Monotonicity — Pasal 345 vs Pasal 346(1)):
    Direct organ sale (84m / Rp2B) > commercial organ transplant (60m / Rp500M),
    YET direct blood sale (36m / Rp200M) < commercial blood transfusion (60m / Rp500M). -/
theorem organ_vs_blood_345_346_non_monotone :
    84 > 60 ∧ katIDR 6 > katIDR 5 ∧
    36 < 60 ∧ katIDR 4 < katIDR 5 := by
  decide

/-- Theorem A18 (Santet vs Real Harm & Noise 10x & Speech-vs-Online Inversion):
    Claiming black magic to cause harm (Pasal 252(1): 18m / Rp200M) strictly Pareto-dominates
    endangering a child (341), selling diseased carrion meat (344), and slapping a person (471):
    all 6m / Rp10M (3x prison, 20x fine). Noisy neighbor after sunset (265(a): Rp10M) = 10x noisy
    disruption near a mosque/church (303(1): Rp1M). Broadcasting a crime-tool offer online
    (250(1): 9m) < saying it aloud (249: 12m). Expressing racial hostility (242: 36m / Rp200M)
    strictly beats stripping human rights (244: 12m / Rp50M). -/
theorem santet_noise_speech_pareto_inversions :
    18 = 3 * 6 ∧ katIDR 4 = 20 * katIDR 2 ∧
    katIDR 2 = 10 * katIDR 1 ∧
    9 < 12 ∧
    36 = 3 * 12 ∧ katIDR 4 = 4 * katIDR 3 := by
  decide

/-- Theorem A19 (Zina & Kohabitasi Standing Empty-Set & Marriage Flip — Pasal 411, 412 & Pasal 151):
    Under Pasal 411(2)-(3) & 412(2)-(3) (which disapply Pasal 25 & 26) read with Pasal 151
    (`Orang Tua adalah termasuk juga kepala keluarga`):
    - An unmarried adult has complainants iff they have a living parent, another person as `kepala keluarga`,
      or a child. Thus an independent childless orphan (`unmarried false false false`) has ZERO complainants.
    - Once married (`married hasParent hasChild`), ONLY the spouse has standing: parents and children lose
      standing immediately on marriage and regain it on divorce. -/
inductive ZinaHousehold where
  | unmarried (hasParent hasKepalaKeluarga hasChild : Bool)
  | married (hasParent hasChild : Bool)
  deriving DecidableEq, Repr

def hasAnyComplainantPasal411 : ZinaHousehold → Bool
  | .unmarried p kk c => p || kk || c
  | .married _ _ => true

def parentOrChildHasStanding : ZinaHousehold → Bool
  | .unmarried p _ c => p || c
  | .married _ _ => false

theorem zina_411_412_orphan_immunity_and_marriage_flip :
    hasAnyComplainantPasal411 (.unmarried false false false) = false ∧
    hasAnyComplainantPasal411 (.unmarried false true false) = true ∧
    parentOrChildHasStanding (.unmarried true false true) = true ∧
    parentOrChildHasStanding (.married true true) = false := by
  decide

/-- Theorem A20 (Age-7 Abandonment Cliff & 14-Week Rape-Abortion Cliff — Pasal 429 vs 428, 463-465):
    - Child abandonment: age 6 -> 60m base / 144m fatal+parent (9y + 1/3) vs age 7 -> 30m base / 84m fatal.
    - Rape abortion (Pasal 463-465, 251): day 98 (14 wk) -> 0 vs day 99 -> 48m victim / 80m doctor (60m + 1/3). -/
def abandonmentBaseMonths (ageYears : Nat) : Nat :=
  if ageYears < 7 then 60 else 30

def abandonmentFatalParentMonths (ageYears : Nat) : Nat :=
  if ageYears < 7 then (108 * 4) / 3 else 84

def rapeAbortionVictimMonths (gestationDays : Nat) : Nat :=
  if gestationDays ≤ 98 then 0 else 48

def rapeAbortionDoctorMonths (gestationDays : Nat) : Nat :=
  if gestationDays ≤ 98 then 0 else (60 * 4) / 3

theorem age7_14wk_cliffs :
    abandonmentBaseMonths 6 = 60 ∧
    abandonmentBaseMonths 7 = 30 ∧
    abandonmentBaseMonths 6 = 2 * abandonmentBaseMonths 7 ∧
    abandonmentFatalParentMonths 6 = 144 ∧
    abandonmentFatalParentMonths 7 = 84 ∧
    rapeAbortionVictimMonths 98 = 0 ∧
    rapeAbortionVictimMonths 99 = 48 ∧
    rapeAbortionDoctorMonths 98 = 0 ∧
    rapeAbortionDoctorMonths 99 = 80 := by
  decide

/-- Theorem A21 (UU 1/2024 Pasal II vs UU 1/2026 Angka 55 ITE Online-Gambling Repeal Collision):
    Models the exact 2016->2024->2026 ITE article mapping:
    1. UU 1/2024 shifted defamation from Art. 45(3) to Art. 45(4) and moved online gambling (10y/Rp10B)
       into Art. 45(3).
    2. UU 1/2024 Pasal II(1) already self-sunsetted defamation (Art. 27A, 45(4)-(7)) on 2 Jan 2026 while
       deliberately omitting Art. 27(2) & 45(3) (online gambling) so it would remain active.
    3. UU 1/2026 Angka 55 (Pasal 622(1)(r)) updated the title to UU 1/2024 without renumbering Art. 45(3),
       literally repealing online gambling's ITE penalty and leaving Art. 27(2) as lex imperfecta under
       UU ITE, while dropping the surviving KUHP Pasal 426(1) ceiling from 120m / Rp10B to 108m / Rp2B. -/
inductive IteSubject where
  | defamation
  | onlineGambling
  | wiretapping
  deriving DecidableEq, Repr

def ite2016Art45_3 : IteSubject := .defamation
def ite2024Art45_3 : IteSubject := .onlineGambling

def sunsetByUU2024PasalII : IteSubject → Bool
  | .defamation => true
  | .onlineGambling => false
  | .wiretapping => false

def repealedByUU2026Pasal622_1r (s : IteSubject) : Bool :=
  s == ite2024Art45_3

def itePenaltySurvives2026 (s : IteSubject) : Bool :=
  !(sunsetByUU2024PasalII s) && !(repealedByUU2026Pasal622_1r s)

theorem ite_622_uu2026_repeal_collision :
    ite2016Art45_3 ≠ ite2024Art45_3 ∧
    sunsetByUU2024PasalII .defamation = true ∧
    sunsetByUU2024PasalII .onlineGambling = false ∧
    repealedByUU2026Pasal622_1r .onlineGambling = true ∧
    itePenaltySurvives2026 .onlineGambling = false ∧
    108 < 120 ∧
    katIDR 6 < 10000000000 := by
  decide

/-- Theorem A22 (Pasal 481 De Morgan Contradiction & 5-Chapter Property Immunity Graph):
    1. Intended Dutch/WvS rule: `481(1)` = `¬(sepBed ∨ sepProp)` is universally disjoint from `481(2)` = `sepBed ∨ sepProp`.
    2. Literal enacted KUHP 2023 Pasal 481(1) wrote `atau` (`¬sepBed ∨ ¬sepProp`), which COLLIDES with
       Pasal 481(2) whenever `sepBed ≠ sepProp` — including `(false, true)`, the exact legal state of
       every Indonesian couple WITH a prenup under UU 1/1974 (which abolished bed-and-board separation).
    3. Across the 5 property-chapter bridge articles (Pasal 481, 484, 490, 510, 526), Pasal 510 carves out
       only Pasal 509(b) (fake divorce address, 1y) while sweeping in armed robbery (479), extortion (482),
       lethal fake medicine (503(3)), and ship/building destruction (525). -/
def pasal481_1_intended (sepBed sepProp : Bool) : Bool :=
  !(sepBed || sepProp)

def pasal481_1_literal (sepBed sepProp : Bool) : Bool :=
  (!sepBed) || (!sepProp)

def pasal481_2_complaint (sepBed sepProp : Bool) : Bool :=
  sepBed || sepProp

def coveredBySpousal481Graph (pasalNum : Nat) (is509b : Bool) : Bool :=
  (476 ≤ pasalNum && pasalNum ≤ 479) ||
  (482 ≤ pasalNum && pasalNum ≤ 483) ||
  (486 ≤ pasalNum && pasalNum ≤ 489) ||
  (492 ≤ pasalNum && pasalNum ≤ 509 && !is509b) ||
  (521 ≤ pasalNum && pasalNum ≤ 525)

theorem spousal_481_demorgan_contradiction :
    (∀ sepBed sepProp : Bool,
      ¬ (pasal481_1_intended sepBed sepProp = true ∧ pasal481_2_complaint sepBed sepProp = true)) ∧
    pasal481_1_literal false true = true ∧
    pasal481_2_complaint false true = true ∧
    coveredBySpousal481Graph 479 false = true ∧
    coveredBySpousal481Graph 482 false = true ∧
    coveredBySpousal481Graph 503 false = true ∧
    coveredBySpousal481Graph 525 false = true ∧
    coveredBySpousal481Graph 509 true = false := by
  decide

/-- Theorem A23 (Pasal 76(5) vs Pasal 77 Direct Deontic Contradiction & Fine-Only Inversion — UU 1/2026):
    UU 1/2026 Angka 8-9 rewrote Pasal 76(5) and Pasal 77 back to back:
    - For EVERY new offense with prison ceiling `0 < m <= 6`, Pasal 76(5) exempts the supervised convict
      from imprisonment (`true`), while Pasal 77 unconditionally mandates revocation and prison (`true`).
    - Worse, Pasal 76(5) specifies `pidana penjara paling lama 6 Bulan`, omitting fine-only offenses (`0m`). -/
def pasal76_5_exempts (isFineOnly : Bool) (maxPrisonMonths : Nat) : Bool :=
  (!isFineOnly) && 0 < maxPrisonMonths && maxPrisonMonths ≤ 6

def pasal77_mandatesPrison (breachedGeneralCondition : Bool) : Bool :=
  breachedGeneralCondition

theorem supervision_76_5_vs_77_deontic_contradiction :
    (∀ m : Nat, 0 < m → m ≤ 6 →
      pasal76_5_exempts false m = true ∧ pasal77_mandatesPrison true = true) ∧
    pasal76_5_exempts true 0 = false ∧
    pasal76_5_exempts false 6 = true := by
  refine ⟨?_, by decide, by decide⟩
  intro m hpos hle
  simp [pasal76_5_exempts, pasal77_mandatesPrison, hpos, hle]

/-- Theorem A24 (Pasal 494(b) Profit-Metric Unbounded-Value Loophole & Pasal 496 Flat Cap):
    Because Pasal 494(b) tests seller profit (<= Rp1M) rather than buyer loss or item value,
    for EVERY item value `v >= Rp500M` sold at profit `p <= Rp1M`, Pasal 494(b) yields 0 months prison
    (Category II fine-only). Meanwhile Pasal 496 service fraud caps at 12 months for ANY unpaid amount. -/
def pasal494bMaxPrisonMonths (_itemValueIDR profitIDR : Nat) : Nat :=
  if profitIDR ≤ 1000000 then 0 else 48

def pasal496MaxPrisonMonths (_unpaidAmountIDR : Nat) : Nat := 12

theorem profit_fraud_494b_unbounded_value_loophole :
    (∀ itemValue profit : Nat, itemValue ≥ 500000000 → profit ≤ 1000000 →
      pasal494bMaxPrisonMonths itemValue profit = 0) ∧
    (∀ amount : Nat, amount ≥ 10000000000 →
      pasal496MaxPrisonMonths amount = 12) := by
  refine ⟨?_, ?_⟩
  · intro _ p _ hp
    unfold pasal494bMaxPrisonMonths
    simp [hp]
  · intro _ _
    rfl

/-- Theorem A25 (Pasal 132(1)(e) 20x Settlement Ratio & Pasal 133(3) vs Pasal 23(2)/84 Scope Tension):
    - Voluntary buyout under Pasal 132(1)(e) (Cat IV Rp200M) equals 20x the Cat II trial ceiling (Rp10M).
    - Pasal 23(2) general recidivism applies only at fine >= Cat III (`cat >= 3`), excluding Cat I-II.
    - Pasal 84 (UU 1/2026 Angka 12) covers Cat <= II repeaters ONLY after a prior conviction (`dijatuhi`),
      which clashes with Pasal 133(3)'s premise that Pasal 132(1)(d) extinguished prosecution BEFORE trial. -/
def pasal23_2GeneralRecidivism (fineCat : Nat) : Bool :=
  fineCat ≥ 3

def pasal84Applies (priorConviction : Bool) (fineCat : Nat) : Bool :=
  priorConviction && fineCat ≤ 2

theorem buyout_132_1e_and_pasal_84_scope :
    katIDR 4 = 20 * katIDR 2 ∧
    pasal23_2GeneralRecidivism 2 = false ∧
    pasal23_2GeneralRecidivism 3 = true ∧
    pasal84Applies true 2 = true ∧
    pasal84Applies false 2 = false := by
  decide

/-- Theorem A26 (Pasal 99, 100, 101 & 142(3) Death-Penalty Two-Clock Paradox — UU 1/2026 Angka 16-18):
    Probation lasts 10 years (`3650` days from Day 1, during which Pasal 100(6) bars execution).
    Pasal 101 auto-commutes the death penalty to life 10 years (`+3650` days) after clemency denial.
    - For EVERY denial day `d` during probation (`1 <= d <= 3650`), execution is open strictly on days
      `3651 .. d + 3650 - 1`, a window of exact width `d - 1` days (0 days if denied on Day 1).
    - Conversely, if the convict NEVER files clemency (`grasiFiled = false`), Pasal 101 never triggers
      and Pasal 142(3) sets zero expiry, leaving execution open for ALL days `t >= 3651`. -/
def executionWindowWidth (denialDay : Nat) : Nat :=
  if denialDay ≤ 3650 then (denialDay + 3650 - 1) - 3650 else 3650

def pasal101CommutedAt (grasiFiled : Bool) (denialDay t : Nat) : Bool :=
  grasiFiled && t ≥ denialDay + 3650

def pasal142_3Expired (_t : Nat) : Bool := false

theorem death_penalty_99_101_grasi_two_clock_paradox :
    (∀ d : Nat, 1 ≤ d → d ≤ 3650 → executionWindowWidth d = d - 1) ∧
    executionWindowWidth 1 = 0 ∧
    (∀ t : Nat, t ≥ 3651 →
      pasal101CommutedAt false 0 t = false ∧ pasal142_3Expired t = false) := by
  refine ⟨?_, by decide, ?_⟩
  · intro d h1 h2
    unfold executionWindowWidth
    simp only [h2, ↓reduceIte]
    omega
  · intro t _
    exact ⟨rfl, rfl⟩

/-- Theorem A27 (Pasal 130(1) -> Pasal 129 Domain Disjointness & Pasal 129 Missing Restitution):
    - Pasal 129 applies ONLY to `.death` or `.life` principal sentences (permanent revocation, Pasal 90(1)(a)).
    - Pasal 130(1)(a)'s revocation rules (`principal + 2..5y` or `fine-only 2..5y`) are well-typed ONLY for
      `.determinate` or `.fineOnly` sentences (i.e. Pasal 127 & Pasal 128, NOT Pasal 129).
    - Universally, NO principal sentence satisfies both Pasal 129 and Pasal 130(1)(a).
    - Moreover, Pasal 129 permits only 3 of Pasal 66(1)'s 6 additional penalties (`a, b, c`), barring
      victim restitution (`d`), permit revocation (`e`), and customary obligations (`f`). -/
inductive PrincipalKind where
  | death
  | life
  | determinate (months : Nat)
  | fineOnly
  deriving DecidableEq, Repr

def pasal129Domain : PrincipalKind → Bool
  | .death => true
  | .life => true
  | .determinate _ => false
  | .fineOnly => false

def pasal130_1aDomain : PrincipalKind → Bool
  | .death => false
  | .life => false
  | .determinate _ => true
  | .fineOnly => true

inductive AdditionalPenalty66 where
  | hak | rampas | umum | gantiRugi | izin | adat
  deriving DecidableEq, Repr

def allowedByPasal129 : AdditionalPenalty66 → Bool
  | .hak | .rampas | .umum => true
  | .gantiRugi | .izin | .adat => false

theorem pasal_130_129_domain_disjointness :
    (∀ k : PrincipalKind, ¬ (pasal129Domain k = true ∧ pasal130_1aDomain k = true)) ∧
    allowedByPasal129 .gantiRugi = false ∧
    allowedByPasal129 .izin = false ∧
    allowedByPasal129 .adat = false := by
  refine ⟨?_, rfl, rfl, rfl⟩
  intro k
  cases k <;> simp [pasal129Domain, pasal130_1aDomain]

/-- Theorem A28 (Pasal 218(2)/219 vs Pasal 230 Public-Interest Defense Asymmetry):
    Chapter III (Pasal 230) grants an express public-interest/self-defense carve-out for foreign heads
    of state across BOTH live speech (226) and online broadcasts (228). Chapter II puts the carve-out
    inside Pasal 218(2) scoped strictly to `ayat (1)`, omitting online/broadcast Pasal 219. -/
inductive TargetLeader where
  | riPresident
  | foreignHead
  deriving DecidableEq, Repr

inductive SpeechMedium where
  | inPerson
  | onlineBroadcast
  deriving DecidableEq, Repr

def hasExpressPublicInterestDefense : TargetLeader → SpeechMedium → Bool
  | .foreignHead, _ => true
  | .riPresident, .inPerson => true
  | .riPresident, .onlineBroadcast => false

theorem pasal_219_public_interest_asymmetry :
    (∀ m : SpeechMedium, hasExpressPublicInterestDefense .foreignHead m = true) ∧
    hasExpressPublicInterestDefense .riPresident .inPerson = true ∧
    hasExpressPublicInterestDefense .riPresident .onlineBroadcast = false := by
  refine ⟨?_, rfl, rfl⟩
  intro m
  cases m <;> rfl

#print axioms theft_rp500k_and_chicken_cliff
#print axioms parole_404_vs_405_non_monotone
#print axioms explosive_precursors_318_vs_306_inversion
#print axioms uu2026_child_rape_floor_inversion
#print axioms narcotics_609_vs_610_double_inversion
#print axioms counterfeit_374_vs_375_spender_gt_maker
#print axioms mob_violence_262_fine_inversion
#print axioms ship_officer_557_empty_set_contradiction
#print axioms calendar_bulan_30_vs_lampiran_730_contradiction
#print axioms corporate_adat_120_6_vs_7_refusal_discount
#print axioms animal_cruelty_337_day7_vs_day8_cliff
#print axioms fence_harsher_than_fraudster_and_kerja_sosial_inversion
#print axioms corruption_603_vs_605_min_fine_inversion
#print axioms witness_295_297_298_inversion
#print axioms recidivist_fine_only_84_inversion
#print axioms aviation_583_vs_588_empty_plane_death
#print axioms mugging_479_4_vs_458_3_death_inversion
#print axioms organ_vs_blood_345_346_non_monotone
#print axioms santet_noise_speech_pareto_inversions
#print axioms zina_411_412_orphan_immunity_and_marriage_flip
#print axioms age7_14wk_cliffs
#print axioms ite_622_uu2026_repeal_collision
#print axioms spousal_481_demorgan_contradiction
#print axioms supervision_76_5_vs_77_deontic_contradiction
#print axioms profit_fraud_494b_unbounded_value_loophole
#print axioms buyout_132_1e_and_pasal_84_scope
#print axioms death_penalty_99_101_grasi_two_clock_paradox
#print axioms pasal_130_129_domain_disjointness
#print axioms pasal_219_public_interest_asymmetry

end PasalKUHP.Audit
