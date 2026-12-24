/-
  Pasal.id — KUHP L1 Structural Linker & UU 1/2026 Bill Linter Kernel (Lean 4.36.0)
  Bommarito Level: L1_structural_linker (full provision-table & edge-graph verification)

  Trusted Computing Base (TCB):
    - Deterministic Python extracts structural provision signatures (`ProvisionSig`) and
      internal cross-reference edges (`RefEdge`) from L0-verified UU 1/2023 & UU 1/2026 texts.
    - Lean 4.36.0's own kernel independently executes the 51-op UU 1/2026 patch algebra
      (`lookupPost2026` + `applyPatchKeys`), validates ALL 661 enacted 2023 edges
      over all 624 provisions, validates ALL 669 post-2026 edges
      over all 623 patched provisions, scans all provisions for dangling Lampiran self-references,
      and filters MK-invalidated cross-references — with STRICTLY ZERO AXIOMS.
-/

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

namespace PasalKUHP.L1

structure PasalKey where
  num : Nat
  suffix : Nat -- 0 = none, 1 = A (e.g. Pasal 599A)
  deriving Repr, DecidableEq

def PasalKey.beq (a b : PasalKey) : Bool :=
  (a.num == b.num) && (a.suffix == b.suffix)

structure ProvisionSig where
  key : PasalKey
  ayats : List Nat
  deletedAyats : List Nat
  ayatHurufs : List (Nat × List Nat)
  fullHurufs : List Nat
  lampiranSelfRefs : List Nat -- Roman numeral: 3 = Lampiran III
  deriving Repr, DecidableEq

structure RefEdge where
  src : PasalKey
  tgt : PasalKey
  tgtAyat : Nat  -- 0 = article-level reference
  tgtHuruf : Nat -- 0 = none, 1 = a, 2 = b, ..., 26 = z, 27+ = aa..
  deriving Repr, DecidableEq

inductive PatchOp where
  | amend (p : ProvisionSig)
  | insert (p : ProvisionSig)
  | delete (key : PasalKey)
  deriving Repr, DecidableEq

inductive PatchKind where
  | amend | insert | delete
  deriving Repr, DecidableEq

def memNat : Nat → List Nat → Bool
  | _, [] => false
  | x, y :: ys => (x == y) || memNat x ys

def memKey : PasalKey → List PasalKey → Bool
  | _, [] => false
  | x, y :: ys => PasalKey.beq x y || memKey x ys

def lookupAyatHurufs : Nat → List (Nat × List Nat) → List Nat
  | _, [] => []
  | a, (k, hs) :: rest => if a == k then hs else lookupAyatHurufs a rest

-- =============================================================================
-- L0-Extracted Structural Provision Tables: All 624 Enacted UU 1/2023 Articles
-- + All 51 Structural UU 1/2026 Pasal VII Patch Operations
-- =============================================================================

def lookup2023Bucket0 : Nat → Nat → Option ProvisionSig
  | 1, 0 => some { key := { num := 1, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 2, 0 => some { key := { num := 2, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 3, 0 => some { key := { num := 3, suffix := 0 }, ayats := [1, 2, 3, 4, 5, 6, 7], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 4, 0 => some { key := { num := 4, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2, 3], lampiranSelfRefs := [] }
  | 5, 0 => some { key := { num := 5, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2, 3, 4, 5, 6, 7, 8, 9], lampiranSelfRefs := [] }
  | 6, 0 => some { key := { num := 6, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 7, 0 => some { key := { num := 7, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 8, 0 => some { key := { num := 8, suffix := 0 }, ayats := [1, 2, 3, 4, 5], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 9, 0 => some { key := { num := 9, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 10, 0 => some { key := { num := 10, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 11, 0 => some { key := { num := 11, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 12, 0 => some { key := { num := 12, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 13, 0 => some { key := { num := 13, suffix := 0 }, ayats := [1, 2, 3, 4, 5], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 14, 0 => some { key := { num := 14, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 15, 0 => some { key := { num := 15, suffix := 0 }, ayats := [1, 2, 3, 4, 5], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 16, 0 => some { key := { num := 16, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 17, 0 => some { key := { num := 17, suffix := 0 }, ayats := [1, 2, 3, 4, 5], deletedAyats := [], ayatHurufs := [(2, [1, 2])], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 18, 0 => some { key := { num := 18, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [(1, [1, 2])], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 19, 0 => some { key := { num := 19, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 20, 0 => some { key := { num := 20, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2, 3, 4], lampiranSelfRefs := [] }
  | 21, 0 => some { key := { num := 21, suffix := 0 }, ayats := [1, 2, 3, 4, 5], deletedAyats := [], ayatHurufs := [(1, [1, 2])], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 22, 0 => some { key := { num := 22, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 23, 0 => some { key := { num := 23, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [(1, [1, 2])], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 24, 0 => some { key := { num := 24, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 25, 0 => some { key := { num := 25, suffix := 0 }, ayats := [1, 2, 3, 4], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 26, 0 => some { key := { num := 26, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 27, 0 => some { key := { num := 27, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 28, 0 => some { key := { num := 28, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 29, 0 => some { key := { num := 29, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [(1, [1, 2])], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 30, 0 => some { key := { num := 30, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 31, 0 => some { key := { num := 31, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 32, 0 => some { key := { num := 32, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 33, 0 => some { key := { num := 33, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 34, 0 => some { key := { num := 34, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 35, 0 => some { key := { num := 35, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 36, 0 => some { key := { num := 36, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 37, 0 => some { key := { num := 37, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 38, 0 => some { key := { num := 38, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 39, 0 => some { key := { num := 39, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 40, 0 => some { key := { num := 40, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 41, 0 => some { key := { num := 41, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 42, 0 => some { key := { num := 42, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 43, 0 => some { key := { num := 43, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 44, 0 => some { key := { num := 44, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 45, 0 => some { key := { num := 45, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 46, 0 => some { key := { num := 46, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 47, 0 => some { key := { num := 47, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 48, 0 => some { key := { num := 48, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2, 3, 4, 5], lampiranSelfRefs := [] }
  | 49, 0 => some { key := { num := 49, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 50, 0 => some { key := { num := 50, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 51, 0 => some { key := { num := 51, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2, 3, 4], lampiranSelfRefs := [] }
  | 52, 0 => some { key := { num := 52, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 53, 0 => some { key := { num := 53, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 54, 0 => some { key := { num := 54, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [(1, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])], fullHurufs := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], lampiranSelfRefs := [] }
  | 55, 0 => some { key := { num := 55, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 56, 0 => some { key := { num := 56, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10], lampiranSelfRefs := [] }
  | 57, 0 => some { key := { num := 57, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 58, 0 => some { key := { num := 58, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2, 3], lampiranSelfRefs := [] }
  | 59, 0 => some { key := { num := 59, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 60, 0 => some { key := { num := 60, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 61, 0 => some { key := { num := 61, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 62, 0 => some { key := { num := 62, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 63, 0 => some { key := { num := 63, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | _, _ => none

def lookup2023Bucket1 : Nat → Nat → Option ProvisionSig
  | 64, 0 => some { key := { num := 64, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2, 3], lampiranSelfRefs := [] }
  | 65, 0 => some { key := { num := 65, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [(1, [1, 2, 3, 4, 5])], fullHurufs := [1, 2, 3, 4, 5], lampiranSelfRefs := [] }
  | 66, 0 => some { key := { num := 66, suffix := 0 }, ayats := [1, 2, 3, 4, 5], deletedAyats := [], ayatHurufs := [(1, [1, 2, 3, 4, 5, 6])], fullHurufs := [1, 2, 3, 4, 5, 6], lampiranSelfRefs := [] }
  | 67, 0 => some { key := { num := 67, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 68, 0 => some { key := { num := 68, suffix := 0 }, ayats := [1, 2, 3, 4], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 69, 0 => some { key := { num := 69, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 70, 0 => some { key := { num := 70, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [(1, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]), (2, [1, 2, 3, 4])], fullHurufs := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], lampiranSelfRefs := [] }
  | 71, 0 => some { key := { num := 71, suffix := 0 }, ayats := [1, 2, 3, 4], deletedAyats := [], ayatHurufs := [(2, [1, 2, 3])], fullHurufs := [1, 2, 3], lampiranSelfRefs := [] }
  | 72, 0 => some { key := { num := 72, suffix := 0 }, ayats := [1, 2, 3, 4, 5], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 73, 0 => some { key := { num := 73, suffix := 0 }, ayats := [1, 2, 3, 4, 5], deletedAyats := [], ayatHurufs := [(1, [1, 2])], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 74, 0 => some { key := { num := 74, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 75, 0 => some { key := { num := 75, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 76, 0 => some { key := { num := 76, suffix := 0 }, ayats := [1, 2, 3, 4, 5, 6, 7], deletedAyats := [], ayatHurufs := [(3, [1, 2])], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 77, 0 => some { key := { num := 77, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 78, 0 => some { key := { num := 78, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 79, 0 => some { key := { num := 79, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [(1, [1, 2, 3, 4, 5, 6, 7, 8])], fullHurufs := [1, 2, 3, 4, 5, 6, 7, 8], lampiranSelfRefs := [] }
  | 80, 0 => some { key := { num := 80, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 81, 0 => some { key := { num := 81, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 82, 0 => some { key := { num := 82, suffix := 0 }, ayats := [1, 2, 3, 4], deletedAyats := [], ayatHurufs := [(2, [1, 2, 3]), (4, [1, 2])], fullHurufs := [1, 2, 3], lampiranSelfRefs := [] }
  | 83, 0 => some { key := { num := 83, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 84, 0 => some { key := { num := 84, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 85, 0 => some { key := { num := 85, suffix := 0 }, ayats := [1, 2, 3, 4, 5, 6, 7, 8, 9], deletedAyats := [], ayatHurufs := [(2, [1, 2, 3, 4, 5, 6, 7]), (7, [1, 2, 3]), (9, [1, 2, 3])], fullHurufs := [1, 2, 3, 4, 5, 6, 7], lampiranSelfRefs := [] }
  | 86, 0 => some { key := { num := 86, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2, 3, 4, 5, 6, 7], lampiranSelfRefs := [] }
  | 87, 0 => some { key := { num := 87, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2, 3], lampiranSelfRefs := [] }
  | 88, 0 => some { key := { num := 88, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 89, 0 => some { key := { num := 89, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2, 3], lampiranSelfRefs := [] }
  | 90, 0 => some { key := { num := 90, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [(1, [1, 2, 3])], fullHurufs := [1, 2, 3], lampiranSelfRefs := [] }
  | 91, 0 => some { key := { num := 91, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2, 3, 4, 5, 6], lampiranSelfRefs := [] }
  | 92, 0 => some { key := { num := 92, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 93, 0 => some { key := { num := 93, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 94, 0 => some { key := { num := 94, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 95, 0 => some { key := { num := 95, suffix := 0 }, ayats := [1, 2, 3, 4, 5], deletedAyats := [], ayatHurufs := [(2, [1, 2, 3])], fullHurufs := [1, 2, 3], lampiranSelfRefs := [] }
  | 96, 0 => some { key := { num := 96, suffix := 0 }, ayats := [1, 2, 3, 4], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 97, 0 => some { key := { num := 97, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 98, 0 => some { key := { num := 98, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 99, 0 => some { key := { num := 99, suffix := 0 }, ayats := [1, 2, 3, 4], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 100, 0 => some { key := { num := 100, suffix := 0 }, ayats := [1, 2, 3, 4, 5, 6], deletedAyats := [], ayatHurufs := [(1, [1, 2])], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 101, 0 => some { key := { num := 101, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 102, 0 => some { key := { num := 102, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 103, 0 => some { key := { num := 103, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [(1, [1, 2, 3, 4, 5]), (2, [1, 2, 3, 4, 5])], fullHurufs := [1, 2, 3, 4, 5], lampiranSelfRefs := [] }
  | 104, 0 => some { key := { num := 104, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 105, 0 => some { key := { num := 105, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [(1, [1, 2]), (2, [1, 2, 3])], fullHurufs := [1, 2, 3], lampiranSelfRefs := [] }
  | 106, 0 => some { key := { num := 106, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [(1, [1, 2, 3])], fullHurufs := [1, 2, 3], lampiranSelfRefs := [] }
  | 107, 0 => some { key := { num := 107, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 108, 0 => some { key := { num := 108, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 109, 0 => some { key := { num := 109, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 110, 0 => some { key := { num := 110, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 111, 0 => some { key := { num := 111, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 112, 0 => some { key := { num := 112, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 113, 0 => some { key := { num := 113, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [(1, [1, 2, 3, 4, 5, 6, 7])], fullHurufs := [1, 2, 3, 4, 5, 6, 7], lampiranSelfRefs := [] }
  | 114, 0 => some { key := { num := 114, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 115, 0 => some { key := { num := 115, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2, 3, 4, 5], lampiranSelfRefs := [] }
  | 116, 0 => some { key := { num := 116, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 117, 0 => some { key := { num := 117, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 118, 0 => some { key := { num := 118, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 119, 0 => some { key := { num := 119, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 120, 0 => some { key := { num := 120, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [(1, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])], fullHurufs := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], lampiranSelfRefs := [] }
  | 121, 0 => some { key := { num := 121, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [(2, [1, 2, 3])], fullHurufs := [1, 2, 3], lampiranSelfRefs := [] }
  | 122, 0 => some { key := { num := 122, suffix := 0 }, ayats := [1, 2, 3, 4], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 123, 0 => some { key := { num := 123, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2, 3], lampiranSelfRefs := [] }
  | 124, 0 => some { key := { num := 124, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 125, 0 => some { key := { num := 125, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 126, 0 => some { key := { num := 126, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 127, 0 => some { key := { num := 127, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | _, _ => none

def lookup2023Bucket2 : Nat → Nat → Option ProvisionSig
  | 128, 0 => some { key := { num := 128, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 129, 0 => some { key := { num := 129, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2, 3], lampiranSelfRefs := [] }
  | 130, 0 => some { key := { num := 130, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [(1, [1, 2, 3])], fullHurufs := [1, 2, 3], lampiranSelfRefs := [] }
  | 131, 0 => some { key := { num := 131, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 132, 0 => some { key := { num := 132, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [(1, [1, 2, 3, 4, 5, 6, 7, 8])], fullHurufs := [1, 2, 3, 4, 5, 6, 7, 8], lampiranSelfRefs := [] }
  | 133, 0 => some { key := { num := 133, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 134, 0 => some { key := { num := 134, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 135, 0 => some { key := { num := 135, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 136, 0 => some { key := { num := 136, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [(1, [1, 2, 3, 4, 5])], fullHurufs := [1, 2, 3, 4, 5], lampiranSelfRefs := [] }
  | 137, 0 => some { key := { num := 137, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 138, 0 => some { key := { num := 138, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 139, 0 => some { key := { num := 139, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 140, 0 => some { key := { num := 140, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2, 3, 4], lampiranSelfRefs := [] }
  | 141, 0 => some { key := { num := 141, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 142, 0 => some { key := { num := 142, suffix := 0 }, ayats := [1, 2, 3, 4], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 143, 0 => some { key := { num := 143, suffix := 0 }, ayats := [1, 2, 3, 4], deletedAyats := [], ayatHurufs := [(4, [1, 2])], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 144, 0 => some { key := { num := 144, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 145, 0 => some { key := { num := 145, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 146, 0 => some { key := { num := 146, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 147, 0 => some { key := { num := 147, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 148, 0 => some { key := { num := 148, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 149, 0 => some { key := { num := 149, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 150, 0 => some { key := { num := 150, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 151, 0 => some { key := { num := 151, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 152, 0 => some { key := { num := 152, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 153, 0 => some { key := { num := 153, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 154, 0 => some { key := { num := 154, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2, 3, 4, 5, 6, 7], lampiranSelfRefs := [] }
  | 155, 0 => some { key := { num := 155, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2, 3, 4, 5, 6, 7, 8], lampiranSelfRefs := [] }
  | 156, 0 => some { key := { num := 156, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 157, 0 => some { key := { num := 157, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 158, 0 => some { key := { num := 158, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 159, 0 => some { key := { num := 159, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 160, 0 => some { key := { num := 160, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 161, 0 => some { key := { num := 161, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 162, 0 => some { key := { num := 162, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 163, 0 => some { key := { num := 163, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 164, 0 => some { key := { num := 164, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 165, 0 => some { key := { num := 165, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 166, 0 => some { key := { num := 166, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 167, 0 => some { key := { num := 167, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 168, 0 => some { key := { num := 168, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 169, 0 => some { key := { num := 169, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 170, 0 => some { key := { num := 170, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 171, 0 => some { key := { num := 171, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 172, 0 => some { key := { num := 172, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 173, 0 => some { key := { num := 173, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 174, 0 => some { key := { num := 174, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 175, 0 => some { key := { num := 175, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 176, 0 => some { key := { num := 176, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 177, 0 => some { key := { num := 177, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 178, 0 => some { key := { num := 178, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 179, 0 => some { key := { num := 179, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 180, 0 => some { key := { num := 180, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 181, 0 => some { key := { num := 181, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 182, 0 => some { key := { num := 182, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 183, 0 => some { key := { num := 183, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 184, 0 => some { key := { num := 184, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 185, 0 => some { key := { num := 185, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 186, 0 => some { key := { num := 186, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 187, 0 => some { key := { num := 187, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 188, 0 => some { key := { num := 188, suffix := 0 }, ayats := [1, 2, 3, 4, 5, 6], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 189, 0 => some { key := { num := 189, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 190, 0 => some { key := { num := 190, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [(2, [1, 2, 3])], fullHurufs := [1, 2, 3], lampiranSelfRefs := [] }
  | 191, 0 => some { key := { num := 191, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | _, _ => none

def lookup2023Bucket3 : Nat → Nat → Option ProvisionSig
  | 192, 0 => some { key := { num := 192, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 193, 0 => some { key := { num := 193, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 194, 0 => some { key := { num := 194, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [(1, [1, 2])], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 195, 0 => some { key := { num := 195, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [(1, [1, 2, 3])], fullHurufs := [1, 2, 3], lampiranSelfRefs := [] }
  | 196, 0 => some { key := { num := 196, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 197, 0 => some { key := { num := 197, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 198, 0 => some { key := { num := 198, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 199, 0 => some { key := { num := 199, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 200, 0 => some { key := { num := 200, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 201, 0 => some { key := { num := 201, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 202, 0 => some { key := { num := 202, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2, 3, 4], lampiranSelfRefs := [] }
  | 203, 0 => some { key := { num := 203, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [(1, [1, 2, 3])], fullHurufs := [1, 2, 3], lampiranSelfRefs := [] }
  | 204, 0 => some { key := { num := 204, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 205, 0 => some { key := { num := 205, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 206, 0 => some { key := { num := 206, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 207, 0 => some { key := { num := 207, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 208, 0 => some { key := { num := 208, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2, 3], lampiranSelfRefs := [] }
  | 209, 0 => some { key := { num := 209, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 210, 0 => some { key := { num := 210, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2, 3], lampiranSelfRefs := [] }
  | 211, 0 => some { key := { num := 211, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 212, 0 => some { key := { num := 212, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [(2, [1, 2]), (3, [1, 2])], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 213, 0 => some { key := { num := 213, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 214, 0 => some { key := { num := 214, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 215, 0 => some { key := { num := 215, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 216, 0 => some { key := { num := 216, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 217, 0 => some { key := { num := 217, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 218, 0 => some { key := { num := 218, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 219, 0 => some { key := { num := 219, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 220, 0 => some { key := { num := 220, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 221, 0 => some { key := { num := 221, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 222, 0 => some { key := { num := 222, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 223, 0 => some { key := { num := 223, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 224, 0 => some { key := { num := 224, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 225, 0 => some { key := { num := 225, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 226, 0 => some { key := { num := 226, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 227, 0 => some { key := { num := 227, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 228, 0 => some { key := { num := 228, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 229, 0 => some { key := { num := 229, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 230, 0 => some { key := { num := 230, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 231, 0 => some { key := { num := 231, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 232, 0 => some { key := { num := 232, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 233, 0 => some { key := { num := 233, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 234, 0 => some { key := { num := 234, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 235, 0 => some { key := { num := 235, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2, 3, 4], lampiranSelfRefs := [] }
  | 236, 0 => some { key := { num := 236, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 237, 0 => some { key := { num := 237, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2, 3], lampiranSelfRefs := [] }
  | 238, 0 => some { key := { num := 238, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 239, 0 => some { key := { num := 239, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 240, 0 => some { key := { num := 240, suffix := 0 }, ayats := [1, 2, 3, 4], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 241, 0 => some { key := { num := 241, suffix := 0 }, ayats := [1, 2, 3, 4], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 242, 0 => some { key := { num := 242, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 243, 0 => some { key := { num := 243, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 244, 0 => some { key := { num := 244, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 245, 0 => some { key := { num := 245, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 246, 0 => some { key := { num := 246, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 247, 0 => some { key := { num := 247, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 248, 0 => some { key := { num := 248, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 249, 0 => some { key := { num := 249, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 250, 0 => some { key := { num := 250, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 251, 0 => some { key := { num := 251, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 252, 0 => some { key := { num := 252, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 253, 0 => some { key := { num := 253, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 254, 0 => some { key := { num := 254, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [(1, [1, 2, 3])], fullHurufs := [1, 2, 3], lampiranSelfRefs := [] }
  | 255, 0 => some { key := { num := 255, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | _, _ => none

def lookup2023Bucket4 : Nat → Nat → Option ProvisionSig
  | 256, 0 => some { key := { num := 256, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 257, 0 => some { key := { num := 257, suffix := 0 }, ayats := [1, 2, 3, 4], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 258, 0 => some { key := { num := 258, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 259, 0 => some { key := { num := 259, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2, 3], lampiranSelfRefs := [] }
  | 260, 0 => some { key := { num := 260, suffix := 0 }, ayats := [1, 2, 3, 4], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 261, 0 => some { key := { num := 261, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 262, 0 => some { key := { num := 262, suffix := 0 }, ayats := [1, 2, 3, 4, 5], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 263, 0 => some { key := { num := 263, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 264, 0 => some { key := { num := 264, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 265, 0 => some { key := { num := 265, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 266, 0 => some { key := { num := 266, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 267, 0 => some { key := { num := 267, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 268, 0 => some { key := { num := 268, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 269, 0 => some { key := { num := 269, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 270, 0 => some { key := { num := 270, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 271, 0 => some { key := { num := 271, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 272, 0 => some { key := { num := 272, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 273, 0 => some { key := { num := 273, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 274, 0 => some { key := { num := 274, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 275, 0 => some { key := { num := 275, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 276, 0 => some { key := { num := 276, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 277, 0 => some { key := { num := 277, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 278, 0 => some { key := { num := 278, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [(1, [1, 2, 3, 4, 5]), (2, [1, 2]), (3, [1, 2, 3])], fullHurufs := [1, 2, 3, 4, 5], lampiranSelfRefs := [] }
  | 279, 0 => some { key := { num := 279, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 280, 0 => some { key := { num := 280, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [(1, [1, 2, 3, 4])], fullHurufs := [1, 2, 3, 4], lampiranSelfRefs := [] }
  | 281, 0 => some { key := { num := 281, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 282, 0 => some { key := { num := 282, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [(1, [1, 2])], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 283, 0 => some { key := { num := 283, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 284, 0 => some { key := { num := 284, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 285, 0 => some { key := { num := 285, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 286, 0 => some { key := { num := 286, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 287, 0 => some { key := { num := 287, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 288, 0 => some { key := { num := 288, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 289, 0 => some { key := { num := 289, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [(1, [1, 2])], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 290, 0 => some { key := { num := 290, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 291, 0 => some { key := { num := 291, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 292, 0 => some { key := { num := 292, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 293, 0 => some { key := { num := 293, suffix := 0 }, ayats := [1, 2, 3, 4], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 294, 0 => some { key := { num := 294, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 295, 0 => some { key := { num := 295, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [(1, [1, 2])], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 296, 0 => some { key := { num := 296, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 297, 0 => some { key := { num := 297, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 298, 0 => some { key := { num := 298, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 299, 0 => some { key := { num := 299, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 300, 0 => some { key := { num := 300, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2, 3], lampiranSelfRefs := [] }
  | 301, 0 => some { key := { num := 301, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 302, 0 => some { key := { num := 302, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 303, 0 => some { key := { num := 303, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 304, 0 => some { key := { num := 304, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 305, 0 => some { key := { num := 305, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 306, 0 => some { key := { num := 306, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 307, 0 => some { key := { num := 307, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 308, 0 => some { key := { num := 308, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 309, 0 => some { key := { num := 309, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 310, 0 => some { key := { num := 310, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 311, 0 => some { key := { num := 311, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 312, 0 => some { key := { num := 312, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 313, 0 => some { key := { num := 313, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 314, 0 => some { key := { num := 314, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 315, 0 => some { key := { num := 315, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 316, 0 => some { key := { num := 316, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 317, 0 => some { key := { num := 317, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 318, 0 => some { key := { num := 318, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 319, 0 => some { key := { num := 319, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2, 3, 4], lampiranSelfRefs := [] }
  | _, _ => none

def lookup2023Bucket5 : Nat → Nat → Option ProvisionSig
  | 320, 0 => some { key := { num := 320, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2, 3], lampiranSelfRefs := [] }
  | 321, 0 => some { key := { num := 321, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2, 3], lampiranSelfRefs := [] }
  | 322, 0 => some { key := { num := 322, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2, 3], lampiranSelfRefs := [] }
  | 323, 0 => some { key := { num := 323, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 324, 0 => some { key := { num := 324, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 325, 0 => some { key := { num := 325, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2, 3, 4], lampiranSelfRefs := [] }
  | 326, 0 => some { key := { num := 326, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2, 3, 4], lampiranSelfRefs := [] }
  | 327, 0 => some { key := { num := 327, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2, 3], lampiranSelfRefs := [] }
  | 328, 0 => some { key := { num := 328, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2, 3], lampiranSelfRefs := [] }
  | 329, 0 => some { key := { num := 329, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2, 3], lampiranSelfRefs := [] }
  | 330, 0 => some { key := { num := 330, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2, 3], lampiranSelfRefs := [] }
  | 331, 0 => some { key := { num := 331, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 332, 0 => some { key := { num := 332, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 333, 0 => some { key := { num := 333, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2, 3, 4, 5, 6, 7, 8, 9], lampiranSelfRefs := [] }
  | 334, 0 => some { key := { num := 334, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2, 3, 4], lampiranSelfRefs := [] }
  | 335, 0 => some { key := { num := 335, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 336, 0 => some { key := { num := 336, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2, 3, 4, 5], lampiranSelfRefs := [] }
  | 337, 0 => some { key := { num := 337, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [(1, [1, 2])], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 338, 0 => some { key := { num := 338, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [(1, [1, 2, 3])], fullHurufs := [1, 2, 3], lampiranSelfRefs := [] }
  | 339, 0 => some { key := { num := 339, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2, 3, 4, 5, 6], lampiranSelfRefs := [] }
  | 340, 0 => some { key := { num := 340, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [(1, [1, 2])], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 341, 0 => some { key := { num := 341, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 342, 0 => some { key := { num := 342, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 343, 0 => some { key := { num := 343, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 344, 0 => some { key := { num := 344, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 345, 0 => some { key := { num := 345, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 346, 0 => some { key := { num := 346, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 347, 0 => some { key := { num := 347, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 348, 0 => some { key := { num := 348, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 349, 0 => some { key := { num := 349, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2, 3], lampiranSelfRefs := [] }
  | 350, 0 => some { key := { num := 350, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 351, 0 => some { key := { num := 351, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 352, 0 => some { key := { num := 352, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 353, 0 => some { key := { num := 353, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 354, 0 => some { key := { num := 354, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 355, 0 => some { key := { num := 355, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 356, 0 => some { key := { num := 356, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 357, 0 => some { key := { num := 357, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 358, 0 => some { key := { num := 358, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 359, 0 => some { key := { num := 359, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [(1, [1, 2])], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 360, 0 => some { key := { num := 360, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 361, 0 => some { key := { num := 361, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 362, 0 => some { key := { num := 362, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 363, 0 => some { key := { num := 363, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 364, 0 => some { key := { num := 364, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 365, 0 => some { key := { num := 365, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 366, 0 => some { key := { num := 366, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 367, 0 => some { key := { num := 367, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 368, 0 => some { key := { num := 368, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 369, 0 => some { key := { num := 369, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 370, 0 => some { key := { num := 370, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 371, 0 => some { key := { num := 371, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 372, 0 => some { key := { num := 372, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [(1, [1, 2, 3])], fullHurufs := [1, 2, 3], lampiranSelfRefs := [] }
  | 373, 0 => some { key := { num := 373, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 374, 0 => some { key := { num := 374, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 375, 0 => some { key := { num := 375, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 376, 0 => some { key := { num := 376, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 377, 0 => some { key := { num := 377, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 378, 0 => some { key := { num := 378, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 379, 0 => some { key := { num := 379, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 380, 0 => some { key := { num := 380, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 381, 0 => some { key := { num := 381, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 382, 0 => some { key := { num := 382, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 383, 0 => some { key := { num := 383, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2, 3], lampiranSelfRefs := [] }
  | _, _ => none

def lookup2023Bucket6 : Nat → Nat → Option ProvisionSig
  | 384, 0 => some { key := { num := 384, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [(1, [1, 2, 3])], fullHurufs := [1, 2, 3], lampiranSelfRefs := [] }
  | 385, 0 => some { key := { num := 385, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [(1, [1, 2, 3, 4])], fullHurufs := [1, 2, 3, 4], lampiranSelfRefs := [] }
  | 386, 0 => some { key := { num := 386, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [(1, [1, 2])], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 387, 0 => some { key := { num := 387, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [(1, [1, 2])], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 388, 0 => some { key := { num := 388, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [(1, [1, 2, 3])], fullHurufs := [1, 2, 3], lampiranSelfRefs := [] }
  | 389, 0 => some { key := { num := 389, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 390, 0 => some { key := { num := 390, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 391, 0 => some { key := { num := 391, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 392, 0 => some { key := { num := 392, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [(1, [1, 2, 3, 4, 5, 6, 7])], fullHurufs := [1, 2, 3, 4, 5, 6, 7], lampiranSelfRefs := [] }
  | 393, 0 => some { key := { num := 393, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 394, 0 => some { key := { num := 394, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 395, 0 => some { key := { num := 395, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 396, 0 => some { key := { num := 396, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 397, 0 => some { key := { num := 397, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 398, 0 => some { key := { num := 398, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [(1, [1, 2])], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 399, 0 => some { key := { num := 399, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 400, 0 => some { key := { num := 400, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 401, 0 => some { key := { num := 401, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 402, 0 => some { key := { num := 402, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [(1, [1, 2])], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 403, 0 => some { key := { num := 403, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 404, 0 => some { key := { num := 404, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 405, 0 => some { key := { num := 405, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 406, 0 => some { key := { num := 406, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 407, 0 => some { key := { num := 407, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 408, 0 => some { key := { num := 408, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 409, 0 => some { key := { num := 409, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 410, 0 => some { key := { num := 410, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 411, 0 => some { key := { num := 411, suffix := 0 }, ayats := [1, 2, 3, 4], deletedAyats := [], ayatHurufs := [(2, [1, 2])], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 412, 0 => some { key := { num := 412, suffix := 0 }, ayats := [1, 2, 3, 4], deletedAyats := [], ayatHurufs := [(2, [1, 2])], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 413, 0 => some { key := { num := 413, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 414, 0 => some { key := { num := 414, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [(1, [1, 2, 3])], fullHurufs := [1, 2, 3], lampiranSelfRefs := [] }
  | 415, 0 => some { key := { num := 415, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 416, 0 => some { key := { num := 416, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 417, 0 => some { key := { num := 417, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 418, 0 => some { key := { num := 418, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [(2, [1, 2])], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 419, 0 => some { key := { num := 419, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 420, 0 => some { key := { num := 420, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 421, 0 => some { key := { num := 421, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 422, 0 => some { key := { num := 422, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 423, 0 => some { key := { num := 423, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 424, 0 => some { key := { num := 424, suffix := 0 }, ayats := [1, 2, 3, 4, 5], deletedAyats := [], ayatHurufs := [(4, [1, 2])], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 425, 0 => some { key := { num := 425, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 426, 0 => some { key := { num := 426, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [(1, [1, 2, 3])], fullHurufs := [1, 2, 3], lampiranSelfRefs := [] }
  | 427, 0 => some { key := { num := 427, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 428, 0 => some { key := { num := 428, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [(3, [1, 2])], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 429, 0 => some { key := { num := 429, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [(2, [1, 2])], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 430, 0 => some { key := { num := 430, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 431, 0 => some { key := { num := 431, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 432, 0 => some { key := { num := 432, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 433, 0 => some { key := { num := 433, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 434, 0 => some { key := { num := 434, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [(2, [1, 2])], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 435, 0 => some { key := { num := 435, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 436, 0 => some { key := { num := 436, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 437, 0 => some { key := { num := 437, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 438, 0 => some { key := { num := 438, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 439, 0 => some { key := { num := 439, suffix := 0 }, ayats := [1, 2, 3, 4], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 440, 0 => some { key := { num := 440, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 441, 0 => some { key := { num := 441, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 442, 0 => some { key := { num := 442, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 443, 0 => some { key := { num := 443, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 444, 0 => some { key := { num := 444, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 445, 0 => some { key := { num := 445, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 446, 0 => some { key := { num := 446, suffix := 0 }, ayats := [1, 2, 3, 4], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 447, 0 => some { key := { num := 447, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | _, _ => none

def lookup2023Bucket7 : Nat → Nat → Option ProvisionSig
  | 448, 0 => some { key := { num := 448, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [(1, [1, 2])], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 449, 0 => some { key := { num := 449, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [(1, [1, 2, 3, 4, 5, 6])], fullHurufs := [1, 2, 3, 4, 5, 6], lampiranSelfRefs := [] }
  | 450, 0 => some { key := { num := 450, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 451, 0 => some { key := { num := 451, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 452, 0 => some { key := { num := 452, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 453, 0 => some { key := { num := 453, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 454, 0 => some { key := { num := 454, suffix := 0 }, ayats := [1, 2, 3, 4, 5], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 455, 0 => some { key := { num := 455, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 456, 0 => some { key := { num := 456, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 457, 0 => some { key := { num := 457, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 458, 0 => some { key := { num := 458, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 459, 0 => some { key := { num := 459, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 460, 0 => some { key := { num := 460, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [(3, [1, 2])], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 461, 0 => some { key := { num := 461, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 462, 0 => some { key := { num := 462, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 463, 0 => some { key := { num := 463, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 464, 0 => some { key := { num := 464, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [(1, [1, 2])], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 465, 0 => some { key := { num := 465, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 466, 0 => some { key := { num := 466, suffix := 0 }, ayats := [1, 2, 3, 4, 5], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 467, 0 => some { key := { num := 467, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 468, 0 => some { key := { num := 468, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 469, 0 => some { key := { num := 469, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 470, 0 => some { key := { num := 470, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2, 3], lampiranSelfRefs := [] }
  | 471, 0 => some { key := { num := 471, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 472, 0 => some { key := { num := 472, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 473, 0 => some { key := { num := 473, suffix := 0 }, ayats := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], deletedAyats := [], ayatHurufs := [(2, [1, 2, 3, 4]), (3, [1, 2, 3])], fullHurufs := [1, 2, 3, 4], lampiranSelfRefs := [] }
  | 474, 0 => some { key := { num := 474, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 475, 0 => some { key := { num := 475, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 476, 0 => some { key := { num := 476, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 477, 0 => some { key := { num := 477, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [(1, [1, 2, 3, 4, 5, 6, 7])], fullHurufs := [1, 2, 3, 4, 5, 6, 7], lampiranSelfRefs := [] }
  | 478, 0 => some { key := { num := 478, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 479, 0 => some { key := { num := 479, suffix := 0 }, ayats := [1, 2, 3, 4], deletedAyats := [], ayatHurufs := [(2, [1, 2, 3, 4])], fullHurufs := [1, 2, 3, 4], lampiranSelfRefs := [] }
  | 480, 0 => some { key := { num := 480, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 481, 0 => some { key := { num := 481, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 482, 0 => some { key := { num := 482, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [(1, [1, 2])], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 483, 0 => some { key := { num := 483, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [(1, [1, 2])], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 484, 0 => some { key := { num := 484, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 485, 0 => some { key := { num := 485, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 486, 0 => some { key := { num := 486, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 487, 0 => some { key := { num := 487, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 488, 0 => some { key := { num := 488, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 489, 0 => some { key := { num := 489, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 490, 0 => some { key := { num := 490, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 491, 0 => some { key := { num := 491, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 492, 0 => some { key := { num := 492, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 493, 0 => some { key := { num := 493, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 494, 0 => some { key := { num := 494, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 495, 0 => some { key := { num := 495, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 496, 0 => some { key := { num := 496, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 497, 0 => some { key := { num := 497, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 498, 0 => some { key := { num := 498, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 499, 0 => some { key := { num := 499, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2, 3], lampiranSelfRefs := [] }
  | 500, 0 => some { key := { num := 500, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 501, 0 => some { key := { num := 501, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 502, 0 => some { key := { num := 502, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2, 3, 4, 5, 6], lampiranSelfRefs := [] }
  | 503, 0 => some { key := { num := 503, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 504, 0 => some { key := { num := 504, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 505, 0 => some { key := { num := 505, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 506, 0 => some { key := { num := 506, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 507, 0 => some { key := { num := 507, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 508, 0 => some { key := { num := 508, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 509, 0 => some { key := { num := 509, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2, 3], lampiranSelfRefs := [] }
  | 510, 0 => some { key := { num := 510, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 511, 0 => some { key := { num := 511, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2, 3], lampiranSelfRefs := [] }
  | _, _ => none

def lookup2023Bucket8 : Nat → Nat → Option ProvisionSig
  | 512, 0 => some { key := { num := 512, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2, 3, 4], lampiranSelfRefs := [] }
  | 513, 0 => some { key := { num := 513, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 514, 0 => some { key := { num := 514, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 515, 0 => some { key := { num := 515, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 516, 0 => some { key := { num := 516, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2, 3], lampiranSelfRefs := [] }
  | 517, 0 => some { key := { num := 517, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 518, 0 => some { key := { num := 518, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 519, 0 => some { key := { num := 519, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 520, 0 => some { key := { num := 520, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [(1, [1, 2, 3, 4])], fullHurufs := [1, 2, 3, 4], lampiranSelfRefs := [] }
  | 521, 0 => some { key := { num := 521, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 522, 0 => some { key := { num := 522, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 523, 0 => some { key := { num := 523, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 524, 0 => some { key := { num := 524, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 525, 0 => some { key := { num := 525, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 526, 0 => some { key := { num := 526, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 527, 0 => some { key := { num := 527, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 528, 0 => some { key := { num := 528, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 529, 0 => some { key := { num := 529, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 530, 0 => some { key := { num := 530, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 531, 0 => some { key := { num := 531, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 532, 0 => some { key := { num := 532, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [(1, [1, 2])], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 533, 0 => some { key := { num := 533, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 534, 0 => some { key := { num := 534, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 535, 0 => some { key := { num := 535, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 536, 0 => some { key := { num := 536, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 537, 0 => some { key := { num := 537, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2, 3, 4], lampiranSelfRefs := [] }
  | 538, 0 => some { key := { num := 538, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 539, 0 => some { key := { num := 539, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 540, 0 => some { key := { num := 540, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 541, 0 => some { key := { num := 541, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 542, 0 => some { key := { num := 542, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 543, 0 => some { key := { num := 543, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 544, 0 => some { key := { num := 544, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 545, 0 => some { key := { num := 545, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 546, 0 => some { key := { num := 546, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 547, 0 => some { key := { num := 547, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 548, 0 => some { key := { num := 548, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 549, 0 => some { key := { num := 549, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 550, 0 => some { key := { num := 550, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 551, 0 => some { key := { num := 551, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 552, 0 => some { key := { num := 552, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 553, 0 => some { key := { num := 553, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [(1, [1, 2]), (2, [1, 2, 3])], fullHurufs := [1, 2, 3], lampiranSelfRefs := [] }
  | 554, 0 => some { key := { num := 554, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [(2, [1, 2, 3])], fullHurufs := [1, 2, 3], lampiranSelfRefs := [] }
  | 555, 0 => some { key := { num := 555, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 556, 0 => some { key := { num := 556, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [(1, [1, 2, 3])], fullHurufs := [1, 2, 3], lampiranSelfRefs := [] }
  | 557, 0 => some { key := { num := 557, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 558, 0 => some { key := { num := 558, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2, 3, 4], lampiranSelfRefs := [] }
  | 559, 0 => some { key := { num := 559, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 560, 0 => some { key := { num := 560, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 561, 0 => some { key := { num := 561, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 562, 0 => some { key := { num := 562, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 563, 0 => some { key := { num := 563, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 564, 0 => some { key := { num := 564, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 565, 0 => some { key := { num := 565, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 566, 0 => some { key := { num := 566, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 567, 0 => some { key := { num := 567, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 568, 0 => some { key := { num := 568, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 569, 0 => some { key := { num := 569, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 570, 0 => some { key := { num := 570, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 571, 0 => some { key := { num := 571, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 572, 0 => some { key := { num := 572, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 573, 0 => some { key := { num := 573, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 574, 0 => some { key := { num := 574, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [(1, [1, 2])], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 575, 0 => some { key := { num := 575, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | _, _ => none

def lookup2023Bucket9 : Nat → Nat → Option ProvisionSig
  | 576, 0 => some { key := { num := 576, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 577, 0 => some { key := { num := 577, suffix := 0 }, ayats := [1, 2, 3, 4], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 578, 0 => some { key := { num := 578, suffix := 0 }, ayats := [1, 2, 3, 4], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 579, 0 => some { key := { num := 579, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [(1, [1, 2])], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 580, 0 => some { key := { num := 580, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [(1, [1, 2, 3, 4, 5, 6])], fullHurufs := [1, 2, 3, 4, 5, 6], lampiranSelfRefs := [] }
  | 581, 0 => some { key := { num := 581, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 582, 0 => some { key := { num := 582, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 583, 0 => some { key := { num := 583, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 584, 0 => some { key := { num := 584, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 585, 0 => some { key := { num := 585, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 586, 0 => some { key := { num := 586, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 587, 0 => some { key := { num := 587, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 588, 0 => some { key := { num := 588, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [(1, [1, 2, 3])], fullHurufs := [1, 2, 3], lampiranSelfRefs := [] }
  | 589, 0 => some { key := { num := 589, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 590, 0 => some { key := { num := 590, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [(3, [1, 2])], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 591, 0 => some { key := { num := 591, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 592, 0 => some { key := { num := 592, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 593, 0 => some { key := { num := 593, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 594, 0 => some { key := { num := 594, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 595, 0 => some { key := { num := 595, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 596, 0 => some { key := { num := 596, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 597, 0 => some { key := { num := 597, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 598, 0 => some { key := { num := 598, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2, 3, 4, 5], lampiranSelfRefs := [] }
  | 599, 0 => some { key := { num := 599, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2, 3, 4], lampiranSelfRefs := [] }
  | 600, 0 => some { key := { num := 600, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 601, 0 => some { key := { num := 601, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 602, 0 => some { key := { num := 602, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 603, 0 => some { key := { num := 603, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 604, 0 => some { key := { num := 604, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 605, 0 => some { key := { num := 605, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [(1, [1, 2])], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 606, 0 => some { key := { num := 606, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 607, 0 => some { key := { num := 607, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [(1, [1, 2, 3]), (2, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26])], fullHurufs := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], lampiranSelfRefs := [] }
  | 608, 0 => some { key := { num := 608, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 609, 0 => some { key := { num := 609, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [(1, [1, 2, 3]), (2, [1, 2, 3])], fullHurufs := [1, 2, 3], lampiranSelfRefs := [] }
  | 610, 0 => some { key := { num := 610, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [(1, [1, 2, 3]), (2, [1, 2, 3])], fullHurufs := [1, 2, 3], lampiranSelfRefs := [] }
  | 611, 0 => some { key := { num := 611, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 612, 0 => some { key := { num := 612, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 613, 0 => some { key := { num := 613, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 614, 0 => some { key := { num := 614, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2, 3, 4], lampiranSelfRefs := [] }
  | 615, 0 => some { key := { num := 615, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [(1, [1, 2])], fullHurufs := [1, 2], lampiranSelfRefs := [] }
  | 616, 0 => some { key := { num := 616, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 617, 0 => some { key := { num := 617, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 618, 0 => some { key := { num := 618, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 619, 0 => some { key := { num := 619, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 620, 0 => some { key := { num := 620, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 621, 0 => some { key := { num := 621, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 622, 0 => some { key := { num := 622, suffix := 0 }, ayats := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], deletedAyats := [], ayatHurufs := [(1, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 54, 81]), (2, [1, 2]), (4, [1, 2, 3, 4, 5]), (5, [1, 2]), (7, [1, 2]), (10, [1, 2, 3, 4, 5]), (11, [1, 2]), (13, [1, 2, 3, 4, 5, 6]), (14, [1, 2, 3]), (15, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]), (16, [1, 2, 3, 4, 5]), (17, [1, 2]), (18, [1, 2, 3, 4]), (21, [1, 2, 3, 4])], fullHurufs := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 54, 81], lampiranSelfRefs := [] }
  | 623, 0 => some { key := { num := 623, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | 624, 0 => some { key := { num := 624, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] }
  | _, _ => none

def lookup2023 (k : PasalKey) : Option ProvisionSig :=
  match k.num / 64 with
  | 0 => lookup2023Bucket0 k.num k.suffix
  | 1 => lookup2023Bucket1 k.num k.suffix
  | 2 => lookup2023Bucket2 k.num k.suffix
  | 3 => lookup2023Bucket3 k.num k.suffix
  | 4 => lookup2023Bucket4 k.num k.suffix
  | 5 => lookup2023Bucket5 k.num k.suffix
  | 6 => lookup2023Bucket6 k.num k.suffix
  | 7 => lookup2023Bucket7 k.num k.suffix
  | 8 => lookup2023Bucket8 k.num k.suffix
  | 9 => lookup2023Bucket9 k.num k.suffix
  | _ => none

def lookupPatchUU1_2026 : Nat → Nat → Option PatchOp
  | 3, 0 => some (PatchOp.amend { key := { num := 3, suffix := 0 }, ayats := [1, 2, 3, 4, 5, 6, 7], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] })
  | 8, 0 => some (PatchOp.amend { key := { num := 8, suffix := 0 }, ayats := [1, 2, 3, 4, 5], deletedAyats := [3], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] })
  | 37, 0 => some (PatchOp.amend { key := { num := 37, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] })
  | 49, 0 => some (PatchOp.amend { key := { num := 49, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] })
  | 66, 0 => some (PatchOp.amend { key := { num := 66, suffix := 0 }, ayats := [1, 2, 3, 4, 5, 6], deletedAyats := [], ayatHurufs := [(1, [1, 2, 3, 4, 5, 6])], fullHurufs := [1, 2, 3, 4, 5, 6], lampiranSelfRefs := [] })
  | 69, 0 => some (PatchOp.amend { key := { num := 69, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] })
  | 76, 0 => some (PatchOp.amend { key := { num := 76, suffix := 0 }, ayats := [1, 2, 3, 4, 5, 6, 7, 8], deletedAyats := [], ayatHurufs := [(3, [1, 2])], fullHurufs := [1, 2], lampiranSelfRefs := [] })
  | 77, 0 => some (PatchOp.amend { key := { num := 77, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] })
  | 82, 0 => some (PatchOp.amend { key := { num := 82, suffix := 0 }, ayats := [1, 2, 3, 4, 5], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [3] })
  | 83, 0 => some (PatchOp.amend { key := { num := 83, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] })
  | 84, 0 => some (PatchOp.amend { key := { num := 84, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] })
  | 90, 0 => some (PatchOp.amend { key := { num := 90, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [(1, [1, 2, 3])], fullHurufs := [1, 2, 3], lampiranSelfRefs := [] })
  | 91, 0 => some (PatchOp.amend { key := { num := 91, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2, 3, 4, 5, 6], lampiranSelfRefs := [] })
  | 95, 0 => some (PatchOp.amend { key := { num := 95, suffix := 0 }, ayats := [1, 2, 3, 4, 5], deletedAyats := [], ayatHurufs := [(2, [1, 2, 3])], fullHurufs := [1, 2, 3], lampiranSelfRefs := [] })
  | 99, 0 => some (PatchOp.amend { key := { num := 99, suffix := 0 }, ayats := [1, 2, 3, 4], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] })
  | 100, 0 => some (PatchOp.amend { key := { num := 100, suffix := 0 }, ayats := [1, 2, 3, 4, 5, 6], deletedAyats := [2, 5], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] })
  | 101, 0 => some (PatchOp.amend { key := { num := 101, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] })
  | 103, 0 => some (PatchOp.amend { key := { num := 103, suffix := 0 }, ayats := [1, 2, 3, 4, 5, 6, 7], deletedAyats := [], ayatHurufs := [(1, [1, 2, 3, 4, 5]), (6, [1, 2, 3, 4, 5])], fullHurufs := [1, 2, 3, 4, 5], lampiranSelfRefs := [] })
  | 120, 0 => some (PatchOp.amend { key := { num := 120, suffix := 0 }, ayats := [1, 2, 3, 4, 5, 6, 7, 8], deletedAyats := [], ayatHurufs := [(1, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])], fullHurufs := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], lampiranSelfRefs := [] })
  | 121, 0 => some (PatchOp.amend { key := { num := 121, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [(2, [1, 2, 3])], fullHurufs := [1, 2, 3], lampiranSelfRefs := [] })
  | 132, 0 => some (PatchOp.amend { key := { num := 132, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [(1, [1, 2, 3, 4, 5, 6, 7, 8]), (2, [1, 2, 3, 4, 5, 6, 7])], fullHurufs := [1, 2, 3, 4, 5, 6, 7, 8], lampiranSelfRefs := [] })
  | 136, 0 => some (PatchOp.amend { key := { num := 136, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [(1, [1, 2, 3, 4, 5])], fullHurufs := [1, 2, 3, 4, 5], lampiranSelfRefs := [] })
  | 196, 0 => some (PatchOp.amend { key := { num := 196, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] })
  | 243, 0 => some (PatchOp.amend { key := { num := 243, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] })
  | 251, 0 => some (PatchOp.amend { key := { num := 251, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] })
  | 263, 0 => some (PatchOp.amend { key := { num := 263, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] })
  | 264, 0 => some (PatchOp.amend { key := { num := 264, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] })
  | 281, 0 => some (PatchOp.amend { key := { num := 281, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] })
  | 295, 0 => some (PatchOp.amend { key := { num := 295, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [(1, [1, 2])], fullHurufs := [1, 2], lampiranSelfRefs := [] })
  | 296, 0 => some (PatchOp.amend { key := { num := 296, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] })
  | 297, 0 => some (PatchOp.amend { key := { num := 297, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] })
  | 299, 0 => some (PatchOp.amend { key := { num := 299, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] })
  | 300, 0 => some (PatchOp.amend { key := { num := 300, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [(1, [1, 2, 3])], fullHurufs := [1, 2, 3], lampiranSelfRefs := [] })
  | 332, 0 => some (PatchOp.amend { key := { num := 332, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] })
  | 375, 0 => some (PatchOp.amend { key := { num := 375, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] })
  | 398, 0 => some (PatchOp.amend { key := { num := 398, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [(1, [1, 2])], fullHurufs := [1, 2], lampiranSelfRefs := [] })
  | 407, 0 => some (PatchOp.amend { key := { num := 407, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] })
  | 455, 0 => some (PatchOp.amend { key := { num := 455, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] })
  | 457, 0 => some (PatchOp.amend { key := { num := 457, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] })
  | 473, 0 => some (PatchOp.amend { key := { num := 473, suffix := 0 }, ayats := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], deletedAyats := [], ayatHurufs := [(2, [1, 2, 3, 4]), (3, [1, 2, 3])], fullHurufs := [1, 2, 3, 4], lampiranSelfRefs := [] })
  | 521, 0 => some (PatchOp.amend { key := { num := 521, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] })
  | 597, 0 => some (PatchOp.amend { key := { num := 597, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] })
  | 599, 1 => some (PatchOp.insert { key := { num := 599, suffix := 1 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] })
  | 605, 0 => some (PatchOp.amend { key := { num := 605, suffix := 0 }, ayats := [], deletedAyats := [], ayatHurufs := [], fullHurufs := [1, 2], lampiranSelfRefs := [] })
  | 606, 0 => some (PatchOp.amend { key := { num := 606, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] })
  | 609, 0 => some (PatchOp.amend { key := { num := 609, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [(1, [1, 2, 3]), (2, [1, 2, 3])], fullHurufs := [1, 2, 3], lampiranSelfRefs := [] })
  | 610, 0 => some (PatchOp.amend { key := { num := 610, suffix := 0 }, ayats := [1, 2], deletedAyats := [], ayatHurufs := [(1, [1, 2, 3]), (2, [1, 2, 3])], fullHurufs := [1, 2, 3], lampiranSelfRefs := [] })
  | 613, 0 => some (PatchOp.amend { key := { num := 613, suffix := 0 }, ayats := [1, 2, 3], deletedAyats := [], ayatHurufs := [], fullHurufs := [], lampiranSelfRefs := [] })
  | 615, 0 => some (PatchOp.delete { num := 615, suffix := 0 })
  | 616, 0 => some (PatchOp.delete { num := 616, suffix := 0 })
  | 622, 0 => some (PatchOp.amend { key := { num := 622, suffix := 0 }, ayats := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], deletedAyats := [14], ayatHurufs := [(1, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 54, 81]), (2, [1, 2]), (4, [1, 2, 3, 4, 5]), (5, [1, 2]), (6, [1, 2]), (7, [1, 2]), (10, [1, 2, 3, 4, 5]), (11, [1, 2]), (13, [1, 2, 3, 4, 5, 6]), (15, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]), (16, [1, 2, 3, 4, 5]), (17, [1, 2]), (18, [1, 2, 3, 4]), (21, [1, 2, 3, 4])], fullHurufs := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 54, 81], lampiranSelfRefs := [] })
  | _, _ => none

def allKeys2023 : List PasalKey := [{ num := 1, suffix := 0 }, { num := 2, suffix := 0 }, { num := 3, suffix := 0 }, { num := 4, suffix := 0 }, { num := 5, suffix := 0 }, { num := 6, suffix := 0 }, { num := 7, suffix := 0 }, { num := 8, suffix := 0 }, { num := 9, suffix := 0 }, { num := 10, suffix := 0 }, { num := 11, suffix := 0 }, { num := 12, suffix := 0 }, { num := 13, suffix := 0 }, { num := 14, suffix := 0 }, { num := 15, suffix := 0 }, { num := 16, suffix := 0 }, { num := 17, suffix := 0 }, { num := 18, suffix := 0 }, { num := 19, suffix := 0 }, { num := 20, suffix := 0 }, { num := 21, suffix := 0 }, { num := 22, suffix := 0 }, { num := 23, suffix := 0 }, { num := 24, suffix := 0 }, { num := 25, suffix := 0 }, { num := 26, suffix := 0 }, { num := 27, suffix := 0 }, { num := 28, suffix := 0 }, { num := 29, suffix := 0 }, { num := 30, suffix := 0 }, { num := 31, suffix := 0 }, { num := 32, suffix := 0 }, { num := 33, suffix := 0 }, { num := 34, suffix := 0 }, { num := 35, suffix := 0 }, { num := 36, suffix := 0 }, { num := 37, suffix := 0 }, { num := 38, suffix := 0 }, { num := 39, suffix := 0 }, { num := 40, suffix := 0 }, { num := 41, suffix := 0 }, { num := 42, suffix := 0 }, { num := 43, suffix := 0 }, { num := 44, suffix := 0 }, { num := 45, suffix := 0 }, { num := 46, suffix := 0 }, { num := 47, suffix := 0 }, { num := 48, suffix := 0 }, { num := 49, suffix := 0 }, { num := 50, suffix := 0 }, { num := 51, suffix := 0 }, { num := 52, suffix := 0 }, { num := 53, suffix := 0 }, { num := 54, suffix := 0 }, { num := 55, suffix := 0 }, { num := 56, suffix := 0 }, { num := 57, suffix := 0 }, { num := 58, suffix := 0 }, { num := 59, suffix := 0 }, { num := 60, suffix := 0 }, { num := 61, suffix := 0 }, { num := 62, suffix := 0 }, { num := 63, suffix := 0 }, { num := 64, suffix := 0 }, { num := 65, suffix := 0 }, { num := 66, suffix := 0 }, { num := 67, suffix := 0 }, { num := 68, suffix := 0 }, { num := 69, suffix := 0 }, { num := 70, suffix := 0 }, { num := 71, suffix := 0 }, { num := 72, suffix := 0 }, { num := 73, suffix := 0 }, { num := 74, suffix := 0 }, { num := 75, suffix := 0 }, { num := 76, suffix := 0 }, { num := 77, suffix := 0 }, { num := 78, suffix := 0 }, { num := 79, suffix := 0 }, { num := 80, suffix := 0 }, { num := 81, suffix := 0 }, { num := 82, suffix := 0 }, { num := 83, suffix := 0 }, { num := 84, suffix := 0 }, { num := 85, suffix := 0 }, { num := 86, suffix := 0 }, { num := 87, suffix := 0 }, { num := 88, suffix := 0 }, { num := 89, suffix := 0 }, { num := 90, suffix := 0 }, { num := 91, suffix := 0 }, { num := 92, suffix := 0 }, { num := 93, suffix := 0 }, { num := 94, suffix := 0 }, { num := 95, suffix := 0 }, { num := 96, suffix := 0 }, { num := 97, suffix := 0 }, { num := 98, suffix := 0 }, { num := 99, suffix := 0 }, { num := 100, suffix := 0 }, { num := 101, suffix := 0 }, { num := 102, suffix := 0 }, { num := 103, suffix := 0 }, { num := 104, suffix := 0 }, { num := 105, suffix := 0 }, { num := 106, suffix := 0 }, { num := 107, suffix := 0 }, { num := 108, suffix := 0 }, { num := 109, suffix := 0 }, { num := 110, suffix := 0 }, { num := 111, suffix := 0 }, { num := 112, suffix := 0 }, { num := 113, suffix := 0 }, { num := 114, suffix := 0 }, { num := 115, suffix := 0 }, { num := 116, suffix := 0 }, { num := 117, suffix := 0 }, { num := 118, suffix := 0 }, { num := 119, suffix := 0 }, { num := 120, suffix := 0 }, { num := 121, suffix := 0 }, { num := 122, suffix := 0 }, { num := 123, suffix := 0 }, { num := 124, suffix := 0 }, { num := 125, suffix := 0 }, { num := 126, suffix := 0 }, { num := 127, suffix := 0 }, { num := 128, suffix := 0 }, { num := 129, suffix := 0 }, { num := 130, suffix := 0 }, { num := 131, suffix := 0 }, { num := 132, suffix := 0 }, { num := 133, suffix := 0 }, { num := 134, suffix := 0 }, { num := 135, suffix := 0 }, { num := 136, suffix := 0 }, { num := 137, suffix := 0 }, { num := 138, suffix := 0 }, { num := 139, suffix := 0 }, { num := 140, suffix := 0 }, { num := 141, suffix := 0 }, { num := 142, suffix := 0 }, { num := 143, suffix := 0 }, { num := 144, suffix := 0 }, { num := 145, suffix := 0 }, { num := 146, suffix := 0 }, { num := 147, suffix := 0 }, { num := 148, suffix := 0 }, { num := 149, suffix := 0 }, { num := 150, suffix := 0 }, { num := 151, suffix := 0 }, { num := 152, suffix := 0 }, { num := 153, suffix := 0 }, { num := 154, suffix := 0 }, { num := 155, suffix := 0 }, { num := 156, suffix := 0 }, { num := 157, suffix := 0 }, { num := 158, suffix := 0 }, { num := 159, suffix := 0 }, { num := 160, suffix := 0 }, { num := 161, suffix := 0 }, { num := 162, suffix := 0 }, { num := 163, suffix := 0 }, { num := 164, suffix := 0 }, { num := 165, suffix := 0 }, { num := 166, suffix := 0 }, { num := 167, suffix := 0 }, { num := 168, suffix := 0 }, { num := 169, suffix := 0 }, { num := 170, suffix := 0 }, { num := 171, suffix := 0 }, { num := 172, suffix := 0 }, { num := 173, suffix := 0 }, { num := 174, suffix := 0 }, { num := 175, suffix := 0 }, { num := 176, suffix := 0 }, { num := 177, suffix := 0 }, { num := 178, suffix := 0 }, { num := 179, suffix := 0 }, { num := 180, suffix := 0 }, { num := 181, suffix := 0 }, { num := 182, suffix := 0 }, { num := 183, suffix := 0 }, { num := 184, suffix := 0 }, { num := 185, suffix := 0 }, { num := 186, suffix := 0 }, { num := 187, suffix := 0 }, { num := 188, suffix := 0 }, { num := 189, suffix := 0 }, { num := 190, suffix := 0 }, { num := 191, suffix := 0 }, { num := 192, suffix := 0 }, { num := 193, suffix := 0 }, { num := 194, suffix := 0 }, { num := 195, suffix := 0 }, { num := 196, suffix := 0 }, { num := 197, suffix := 0 }, { num := 198, suffix := 0 }, { num := 199, suffix := 0 }, { num := 200, suffix := 0 }, { num := 201, suffix := 0 }, { num := 202, suffix := 0 }, { num := 203, suffix := 0 }, { num := 204, suffix := 0 }, { num := 205, suffix := 0 }, { num := 206, suffix := 0 }, { num := 207, suffix := 0 }, { num := 208, suffix := 0 }, { num := 209, suffix := 0 }, { num := 210, suffix := 0 }, { num := 211, suffix := 0 }, { num := 212, suffix := 0 }, { num := 213, suffix := 0 }, { num := 214, suffix := 0 }, { num := 215, suffix := 0 }, { num := 216, suffix := 0 }, { num := 217, suffix := 0 }, { num := 218, suffix := 0 }, { num := 219, suffix := 0 }, { num := 220, suffix := 0 }, { num := 221, suffix := 0 }, { num := 222, suffix := 0 }, { num := 223, suffix := 0 }, { num := 224, suffix := 0 }, { num := 225, suffix := 0 }, { num := 226, suffix := 0 }, { num := 227, suffix := 0 }, { num := 228, suffix := 0 }, { num := 229, suffix := 0 }, { num := 230, suffix := 0 }, { num := 231, suffix := 0 }, { num := 232, suffix := 0 }, { num := 233, suffix := 0 }, { num := 234, suffix := 0 }, { num := 235, suffix := 0 }, { num := 236, suffix := 0 }, { num := 237, suffix := 0 }, { num := 238, suffix := 0 }, { num := 239, suffix := 0 }, { num := 240, suffix := 0 }, { num := 241, suffix := 0 }, { num := 242, suffix := 0 }, { num := 243, suffix := 0 }, { num := 244, suffix := 0 }, { num := 245, suffix := 0 }, { num := 246, suffix := 0 }, { num := 247, suffix := 0 }, { num := 248, suffix := 0 }, { num := 249, suffix := 0 }, { num := 250, suffix := 0 }, { num := 251, suffix := 0 }, { num := 252, suffix := 0 }, { num := 253, suffix := 0 }, { num := 254, suffix := 0 }, { num := 255, suffix := 0 }, { num := 256, suffix := 0 }, { num := 257, suffix := 0 }, { num := 258, suffix := 0 }, { num := 259, suffix := 0 }, { num := 260, suffix := 0 }, { num := 261, suffix := 0 }, { num := 262, suffix := 0 }, { num := 263, suffix := 0 }, { num := 264, suffix := 0 }, { num := 265, suffix := 0 }, { num := 266, suffix := 0 }, { num := 267, suffix := 0 }, { num := 268, suffix := 0 }, { num := 269, suffix := 0 }, { num := 270, suffix := 0 }, { num := 271, suffix := 0 }, { num := 272, suffix := 0 }, { num := 273, suffix := 0 }, { num := 274, suffix := 0 }, { num := 275, suffix := 0 }, { num := 276, suffix := 0 }, { num := 277, suffix := 0 }, { num := 278, suffix := 0 }, { num := 279, suffix := 0 }, { num := 280, suffix := 0 }, { num := 281, suffix := 0 }, { num := 282, suffix := 0 }, { num := 283, suffix := 0 }, { num := 284, suffix := 0 }, { num := 285, suffix := 0 }, { num := 286, suffix := 0 }, { num := 287, suffix := 0 }, { num := 288, suffix := 0 }, { num := 289, suffix := 0 }, { num := 290, suffix := 0 }, { num := 291, suffix := 0 }, { num := 292, suffix := 0 }, { num := 293, suffix := 0 }, { num := 294, suffix := 0 }, { num := 295, suffix := 0 }, { num := 296, suffix := 0 }, { num := 297, suffix := 0 }, { num := 298, suffix := 0 }, { num := 299, suffix := 0 }, { num := 300, suffix := 0 }, { num := 301, suffix := 0 }, { num := 302, suffix := 0 }, { num := 303, suffix := 0 }, { num := 304, suffix := 0 }, { num := 305, suffix := 0 }, { num := 306, suffix := 0 }, { num := 307, suffix := 0 }, { num := 308, suffix := 0 }, { num := 309, suffix := 0 }, { num := 310, suffix := 0 }, { num := 311, suffix := 0 }, { num := 312, suffix := 0 }, { num := 313, suffix := 0 }, { num := 314, suffix := 0 }, { num := 315, suffix := 0 }, { num := 316, suffix := 0 }, { num := 317, suffix := 0 }, { num := 318, suffix := 0 }, { num := 319, suffix := 0 }, { num := 320, suffix := 0 }, { num := 321, suffix := 0 }, { num := 322, suffix := 0 }, { num := 323, suffix := 0 }, { num := 324, suffix := 0 }, { num := 325, suffix := 0 }, { num := 326, suffix := 0 }, { num := 327, suffix := 0 }, { num := 328, suffix := 0 }, { num := 329, suffix := 0 }, { num := 330, suffix := 0 }, { num := 331, suffix := 0 }, { num := 332, suffix := 0 }, { num := 333, suffix := 0 }, { num := 334, suffix := 0 }, { num := 335, suffix := 0 }, { num := 336, suffix := 0 }, { num := 337, suffix := 0 }, { num := 338, suffix := 0 }, { num := 339, suffix := 0 }, { num := 340, suffix := 0 }, { num := 341, suffix := 0 }, { num := 342, suffix := 0 }, { num := 343, suffix := 0 }, { num := 344, suffix := 0 }, { num := 345, suffix := 0 }, { num := 346, suffix := 0 }, { num := 347, suffix := 0 }, { num := 348, suffix := 0 }, { num := 349, suffix := 0 }, { num := 350, suffix := 0 }, { num := 351, suffix := 0 }, { num := 352, suffix := 0 }, { num := 353, suffix := 0 }, { num := 354, suffix := 0 }, { num := 355, suffix := 0 }, { num := 356, suffix := 0 }, { num := 357, suffix := 0 }, { num := 358, suffix := 0 }, { num := 359, suffix := 0 }, { num := 360, suffix := 0 }, { num := 361, suffix := 0 }, { num := 362, suffix := 0 }, { num := 363, suffix := 0 }, { num := 364, suffix := 0 }, { num := 365, suffix := 0 }, { num := 366, suffix := 0 }, { num := 367, suffix := 0 }, { num := 368, suffix := 0 }, { num := 369, suffix := 0 }, { num := 370, suffix := 0 }, { num := 371, suffix := 0 }, { num := 372, suffix := 0 }, { num := 373, suffix := 0 }, { num := 374, suffix := 0 }, { num := 375, suffix := 0 }, { num := 376, suffix := 0 }, { num := 377, suffix := 0 }, { num := 378, suffix := 0 }, { num := 379, suffix := 0 }, { num := 380, suffix := 0 }, { num := 381, suffix := 0 }, { num := 382, suffix := 0 }, { num := 383, suffix := 0 }, { num := 384, suffix := 0 }, { num := 385, suffix := 0 }, { num := 386, suffix := 0 }, { num := 387, suffix := 0 }, { num := 388, suffix := 0 }, { num := 389, suffix := 0 }, { num := 390, suffix := 0 }, { num := 391, suffix := 0 }, { num := 392, suffix := 0 }, { num := 393, suffix := 0 }, { num := 394, suffix := 0 }, { num := 395, suffix := 0 }, { num := 396, suffix := 0 }, { num := 397, suffix := 0 }, { num := 398, suffix := 0 }, { num := 399, suffix := 0 }, { num := 400, suffix := 0 }, { num := 401, suffix := 0 }, { num := 402, suffix := 0 }, { num := 403, suffix := 0 }, { num := 404, suffix := 0 }, { num := 405, suffix := 0 }, { num := 406, suffix := 0 }, { num := 407, suffix := 0 }, { num := 408, suffix := 0 }, { num := 409, suffix := 0 }, { num := 410, suffix := 0 }, { num := 411, suffix := 0 }, { num := 412, suffix := 0 }, { num := 413, suffix := 0 }, { num := 414, suffix := 0 }, { num := 415, suffix := 0 }, { num := 416, suffix := 0 }, { num := 417, suffix := 0 }, { num := 418, suffix := 0 }, { num := 419, suffix := 0 }, { num := 420, suffix := 0 }, { num := 421, suffix := 0 }, { num := 422, suffix := 0 }, { num := 423, suffix := 0 }, { num := 424, suffix := 0 }, { num := 425, suffix := 0 }, { num := 426, suffix := 0 }, { num := 427, suffix := 0 }, { num := 428, suffix := 0 }, { num := 429, suffix := 0 }, { num := 430, suffix := 0 }, { num := 431, suffix := 0 }, { num := 432, suffix := 0 }, { num := 433, suffix := 0 }, { num := 434, suffix := 0 }, { num := 435, suffix := 0 }, { num := 436, suffix := 0 }, { num := 437, suffix := 0 }, { num := 438, suffix := 0 }, { num := 439, suffix := 0 }, { num := 440, suffix := 0 }, { num := 441, suffix := 0 }, { num := 442, suffix := 0 }, { num := 443, suffix := 0 }, { num := 444, suffix := 0 }, { num := 445, suffix := 0 }, { num := 446, suffix := 0 }, { num := 447, suffix := 0 }, { num := 448, suffix := 0 }, { num := 449, suffix := 0 }, { num := 450, suffix := 0 }, { num := 451, suffix := 0 }, { num := 452, suffix := 0 }, { num := 453, suffix := 0 }, { num := 454, suffix := 0 }, { num := 455, suffix := 0 }, { num := 456, suffix := 0 }, { num := 457, suffix := 0 }, { num := 458, suffix := 0 }, { num := 459, suffix := 0 }, { num := 460, suffix := 0 }, { num := 461, suffix := 0 }, { num := 462, suffix := 0 }, { num := 463, suffix := 0 }, { num := 464, suffix := 0 }, { num := 465, suffix := 0 }, { num := 466, suffix := 0 }, { num := 467, suffix := 0 }, { num := 468, suffix := 0 }, { num := 469, suffix := 0 }, { num := 470, suffix := 0 }, { num := 471, suffix := 0 }, { num := 472, suffix := 0 }, { num := 473, suffix := 0 }, { num := 474, suffix := 0 }, { num := 475, suffix := 0 }, { num := 476, suffix := 0 }, { num := 477, suffix := 0 }, { num := 478, suffix := 0 }, { num := 479, suffix := 0 }, { num := 480, suffix := 0 }, { num := 481, suffix := 0 }, { num := 482, suffix := 0 }, { num := 483, suffix := 0 }, { num := 484, suffix := 0 }, { num := 485, suffix := 0 }, { num := 486, suffix := 0 }, { num := 487, suffix := 0 }, { num := 488, suffix := 0 }, { num := 489, suffix := 0 }, { num := 490, suffix := 0 }, { num := 491, suffix := 0 }, { num := 492, suffix := 0 }, { num := 493, suffix := 0 }, { num := 494, suffix := 0 }, { num := 495, suffix := 0 }, { num := 496, suffix := 0 }, { num := 497, suffix := 0 }, { num := 498, suffix := 0 }, { num := 499, suffix := 0 }, { num := 500, suffix := 0 }, { num := 501, suffix := 0 }, { num := 502, suffix := 0 }, { num := 503, suffix := 0 }, { num := 504, suffix := 0 }, { num := 505, suffix := 0 }, { num := 506, suffix := 0 }, { num := 507, suffix := 0 }, { num := 508, suffix := 0 }, { num := 509, suffix := 0 }, { num := 510, suffix := 0 }, { num := 511, suffix := 0 }, { num := 512, suffix := 0 }, { num := 513, suffix := 0 }, { num := 514, suffix := 0 }, { num := 515, suffix := 0 }, { num := 516, suffix := 0 }, { num := 517, suffix := 0 }, { num := 518, suffix := 0 }, { num := 519, suffix := 0 }, { num := 520, suffix := 0 }, { num := 521, suffix := 0 }, { num := 522, suffix := 0 }, { num := 523, suffix := 0 }, { num := 524, suffix := 0 }, { num := 525, suffix := 0 }, { num := 526, suffix := 0 }, { num := 527, suffix := 0 }, { num := 528, suffix := 0 }, { num := 529, suffix := 0 }, { num := 530, suffix := 0 }, { num := 531, suffix := 0 }, { num := 532, suffix := 0 }, { num := 533, suffix := 0 }, { num := 534, suffix := 0 }, { num := 535, suffix := 0 }, { num := 536, suffix := 0 }, { num := 537, suffix := 0 }, { num := 538, suffix := 0 }, { num := 539, suffix := 0 }, { num := 540, suffix := 0 }, { num := 541, suffix := 0 }, { num := 542, suffix := 0 }, { num := 543, suffix := 0 }, { num := 544, suffix := 0 }, { num := 545, suffix := 0 }, { num := 546, suffix := 0 }, { num := 547, suffix := 0 }, { num := 548, suffix := 0 }, { num := 549, suffix := 0 }, { num := 550, suffix := 0 }, { num := 551, suffix := 0 }, { num := 552, suffix := 0 }, { num := 553, suffix := 0 }, { num := 554, suffix := 0 }, { num := 555, suffix := 0 }, { num := 556, suffix := 0 }, { num := 557, suffix := 0 }, { num := 558, suffix := 0 }, { num := 559, suffix := 0 }, { num := 560, suffix := 0 }, { num := 561, suffix := 0 }, { num := 562, suffix := 0 }, { num := 563, suffix := 0 }, { num := 564, suffix := 0 }, { num := 565, suffix := 0 }, { num := 566, suffix := 0 }, { num := 567, suffix := 0 }, { num := 568, suffix := 0 }, { num := 569, suffix := 0 }, { num := 570, suffix := 0 }, { num := 571, suffix := 0 }, { num := 572, suffix := 0 }, { num := 573, suffix := 0 }, { num := 574, suffix := 0 }, { num := 575, suffix := 0 }, { num := 576, suffix := 0 }, { num := 577, suffix := 0 }, { num := 578, suffix := 0 }, { num := 579, suffix := 0 }, { num := 580, suffix := 0 }, { num := 581, suffix := 0 }, { num := 582, suffix := 0 }, { num := 583, suffix := 0 }, { num := 584, suffix := 0 }, { num := 585, suffix := 0 }, { num := 586, suffix := 0 }, { num := 587, suffix := 0 }, { num := 588, suffix := 0 }, { num := 589, suffix := 0 }, { num := 590, suffix := 0 }, { num := 591, suffix := 0 }, { num := 592, suffix := 0 }, { num := 593, suffix := 0 }, { num := 594, suffix := 0 }, { num := 595, suffix := 0 }, { num := 596, suffix := 0 }, { num := 597, suffix := 0 }, { num := 598, suffix := 0 }, { num := 599, suffix := 0 }, { num := 600, suffix := 0 }, { num := 601, suffix := 0 }, { num := 602, suffix := 0 }, { num := 603, suffix := 0 }, { num := 604, suffix := 0 }, { num := 605, suffix := 0 }, { num := 606, suffix := 0 }, { num := 607, suffix := 0 }, { num := 608, suffix := 0 }, { num := 609, suffix := 0 }, { num := 610, suffix := 0 }, { num := 611, suffix := 0 }, { num := 612, suffix := 0 }, { num := 613, suffix := 0 }, { num := 614, suffix := 0 }, { num := 615, suffix := 0 }, { num := 616, suffix := 0 }, { num := 617, suffix := 0 }, { num := 618, suffix := 0 }, { num := 619, suffix := 0 }, { num := 620, suffix := 0 }, { num := 621, suffix := 0 }, { num := 622, suffix := 0 }, { num := 623, suffix := 0 }, { num := 624, suffix := 0 }]

def patchKeyOpsUU1_2026 : List (Nat × Nat × PatchKind) := [
  (3, 0, PatchKind.amend),
  (8, 0, PatchKind.amend),
  (37, 0, PatchKind.amend),
  (49, 0, PatchKind.amend),
  (66, 0, PatchKind.amend),
  (69, 0, PatchKind.amend),
  (76, 0, PatchKind.amend),
  (77, 0, PatchKind.amend),
  (82, 0, PatchKind.amend),
  (83, 0, PatchKind.amend),
  (84, 0, PatchKind.amend),
  (90, 0, PatchKind.amend),
  (91, 0, PatchKind.amend),
  (95, 0, PatchKind.amend),
  (99, 0, PatchKind.amend),
  (100, 0, PatchKind.amend),
  (101, 0, PatchKind.amend),
  (103, 0, PatchKind.amend),
  (120, 0, PatchKind.amend),
  (121, 0, PatchKind.amend),
  (132, 0, PatchKind.amend),
  (136, 0, PatchKind.amend),
  (196, 0, PatchKind.amend),
  (243, 0, PatchKind.amend),
  (251, 0, PatchKind.amend),
  (263, 0, PatchKind.amend),
  (264, 0, PatchKind.amend),
  (281, 0, PatchKind.amend),
  (295, 0, PatchKind.amend),
  (296, 0, PatchKind.amend),
  (297, 0, PatchKind.amend),
  (299, 0, PatchKind.amend),
  (300, 0, PatchKind.amend),
  (332, 0, PatchKind.amend),
  (375, 0, PatchKind.amend),
  (398, 0, PatchKind.amend),
  (407, 0, PatchKind.amend),
  (455, 0, PatchKind.amend),
  (457, 0, PatchKind.amend),
  (473, 0, PatchKind.amend),
  (521, 0, PatchKind.amend),
  (597, 0, PatchKind.amend),
  (605, 0, PatchKind.amend),
  (606, 0, PatchKind.amend),
  (609, 0, PatchKind.amend),
  (610, 0, PatchKind.amend),
  (613, 0, PatchKind.amend),
  (622, 0, PatchKind.amend),
  (599, 1, PatchKind.insert),
  (615, 0, PatchKind.delete),
  (616, 0, PatchKind.delete)
]

/-- Apply patch-op key additions/deletions to compute the living key set post-UU 1/2026. -/
def applyPatchKeys (keys : List PasalKey) (ops : List (Nat × Nat × PatchKind)) : List PasalKey :=
  ops.foldl (fun acc (n, s, kind) =>
    let k : PasalKey := { num := n, suffix := s }
    match kind with
    | PatchKind.amend => acc
    | PatchKind.insert => if memKey k acc then acc else acc ++ [k]
    | PatchKind.delete => acc.filter (fun x => !PasalKey.beq x k)
  ) keys

/-- Post-UU 1/2026 provision lookup: applies `lookupPatchUU1_2026` directly over `lookup2023`. -/
def lookupPost2026 (k : PasalKey) : Option ProvisionSig :=
  match lookupPatchUU1_2026 k.num k.suffix with
  | some (PatchOp.amend p) => some p
  | some (PatchOp.insert p) => some p
  | some (PatchOp.delete _) => none
  | none => lookup2023 k

def isEdgeValid (lookup : PasalKey → Option ProvisionSig) (e : RefEdge) : Bool :=
  match lookup e.tgt with
  | none => false
  | some target =>
      if e.tgtAyat > 0 then
        if !memNat e.tgtAyat target.ayats then false
        else if memNat e.tgtAyat target.deletedAyats then false
        else if e.tgtHuruf > 0 then memNat e.tgtHuruf (lookupAyatHurufs e.tgtAyat target.ayatHurufs)
        else true
      else if e.tgtHuruf > 0 then
        memNat e.tgtHuruf target.fullHurufs
      else
        true

def findDanglingEdges (lookup : PasalKey → Option ProvisionSig) (edges : List RefEdge) : List RefEdge :=
  edges.filter (fun e => !isEdgeValid lookup e)

def collectLampiranFaults (statuteLampiranCount : Nat) (lookup : PasalKey → Option ProvisionSig) (keys : List PasalKey) : List (Nat × Nat) :=
  if statuteLampiranCount > 0 then []
  else keys.foldr (fun k acc =>
    match lookup k with
    | none => acc
    | some p => (p.lampiranSelfRefs.map (fun r => (p.key.num, r))) ++ acc
  ) []

def findMkAffectedEdges (edges : List RefEdge) (invalidatedKeys : List PasalKey) : List RefEdge :=
  edges.filter (fun e => !PasalKey.beq e.src e.tgt && memKey e.tgt invalidatedKeys)

-- =============================================================================
-- All Extracted Internal Cross-Reference Edges (2023 & Post-UU 1/2026)
-- =============================================================================

def edges2023 : List RefEdge := [
  { src := { num := 2, suffix := 0 }, tgt := { num := 1, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 2, suffix := 0 }, tgt := { num := 2, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 3, suffix := 0 }, tgt := { num := 3, suffix := 0 }, tgtAyat := 2, tgtHuruf := 0 },
  { src := { num := 3, suffix := 0 }, tgt := { num := 3, suffix := 0 }, tgtAyat := 4, tgtHuruf := 0 },
  { src := { num := 3, suffix := 0 }, tgt := { num := 3, suffix := 0 }, tgtAyat := 3, tgtHuruf := 0 },
  { src := { num := 8, suffix := 0 }, tgt := { num := 8, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 8, suffix := 0 }, tgt := { num := 8, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 8, suffix := 0 }, tgt := { num := 8, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 8, suffix := 0 }, tgt := { num := 8, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 9, suffix := 0 }, tgt := { num := 4, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 9, suffix := 0 }, tgt := { num := 8, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 16, suffix := 0 }, tgt := { num := 15, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 17, suffix := 0 }, tgt := { num := 17, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 18, suffix := 0 }, tgt := { num := 17, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 18, suffix := 0 }, tgt := { num := 18, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 21, suffix := 0 }, tgt := { num := 21, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 22, suffix := 0 }, tgt := { num := 20, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 22, suffix := 0 }, tgt := { num := 21, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 23, suffix := 0 }, tgt := { num := 23, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 23, suffix := 0 }, tgt := { num := 23, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 25, suffix := 0 }, tgt := { num := 25, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 25, suffix := 0 }, tgt := { num := 25, suffix := 0 }, tgtAyat := 2, tgtHuruf := 0 },
  { src := { num := 25, suffix := 0 }, tgt := { num := 25, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 26, suffix := 0 }, tgt := { num := 26, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 26, suffix := 0 }, tgt := { num := 26, suffix := 0 }, tgtAyat := 2, tgtHuruf := 0 },
  { src := { num := 28, suffix := 0 }, tgt := { num := 28, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 29, suffix := 0 }, tgt := { num := 29, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 35, suffix := 0 }, tgt := { num := 12, suffix := 0 }, tgtAyat := 2, tgtHuruf := 0 },
  { src := { num := 45, suffix := 0 }, tgt := { num := 45, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 47, suffix := 0 }, tgt := { num := 46, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 48, suffix := 0 }, tgt := { num := 46, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 48, suffix := 0 }, tgt := { num := 47, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 49, suffix := 0 }, tgt := { num := 48, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 53, suffix := 0 }, tgt := { num := 53, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 59, suffix := 0 }, tgt := { num := 58, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 60, suffix := 0 }, tgt := { num := 60, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 61, suffix := 0 }, tgt := { num := 61, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 62, suffix := 0 }, tgt := { num := 62, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 65, suffix := 0 }, tgt := { num := 64, suffix := 0 }, tgtAyat := 0, tgtHuruf := 1 },
  { src := { num := 65, suffix := 0 }, tgt := { num := 65, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 66, suffix := 0 }, tgt := { num := 64, suffix := 0 }, tgtAyat := 0, tgtHuruf := 2 },
  { src := { num := 66, suffix := 0 }, tgt := { num := 66, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 66, suffix := 0 }, tgt := { num := 66, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 67, suffix := 0 }, tgt := { num := 64, suffix := 0 }, tgtAyat := 0, tgtHuruf := 3 },
  { src := { num := 69, suffix := 0 }, tgt := { num := 69, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 70, suffix := 0 }, tgt := { num := 51, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 70, suffix := 0 }, tgt := { num := 54, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 70, suffix := 0 }, tgt := { num := 70, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 71, suffix := 0 }, tgt := { num := 51, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 71, suffix := 0 }, tgt := { num := 54, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 71, suffix := 0 }, tgt := { num := 71, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 71, suffix := 0 }, tgt := { num := 71, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 71, suffix := 0 }, tgt := { num := 71, suffix := 0 }, tgtAyat := 2, tgtHuruf := 3 },
  { src := { num := 72, suffix := 0 }, tgt := { num := 72, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 72, suffix := 0 }, tgt := { num := 72, suffix := 0 }, tgtAyat := 3, tgtHuruf := 0 },
  { src := { num := 72, suffix := 0 }, tgt := { num := 72, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 73, suffix := 0 }, tgt := { num := 72, suffix := 0 }, tgtAyat := 3, tgtHuruf := 0 },
  { src := { num := 73, suffix := 0 }, tgt := { num := 73, suffix := 0 }, tgtAyat := 1, tgtHuruf := 2 },
  { src := { num := 73, suffix := 0 }, tgt := { num := 73, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 73, suffix := 0 }, tgt := { num := 73, suffix := 0 }, tgtAyat := 3, tgtHuruf := 0 },
  { src := { num := 73, suffix := 0 }, tgt := { num := 73, suffix := 0 }, tgtAyat := 4, tgtHuruf := 0 },
  { src := { num := 74, suffix := 0 }, tgt := { num := 74, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 74, suffix := 0 }, tgt := { num := 74, suffix := 0 }, tgtAyat := 2, tgtHuruf := 0 },
  { src := { num := 75, suffix := 0 }, tgt := { num := 51, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 75, suffix := 0 }, tgt := { num := 54, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 75, suffix := 0 }, tgt := { num := 70, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 76, suffix := 0 }, tgt := { num := 75, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 76, suffix := 0 }, tgt := { num := 76, suffix := 0 }, tgtAyat := 2, tgtHuruf := 0 },
  { src := { num := 76, suffix := 0 }, tgt := { num := 76, suffix := 0 }, tgtAyat := 2, tgtHuruf := 0 },
  { src := { num := 80, suffix := 0 }, tgt := { num := 80, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 81, suffix := 0 }, tgt := { num := 81, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 81, suffix := 0 }, tgt := { num := 81, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 82, suffix := 0 }, tgt := { num := 81, suffix := 0 }, tgtAyat := 3, tgtHuruf := 0 },
  { src := { num := 82, suffix := 0 }, tgt := { num := 76, suffix := 0 }, tgtAyat := 2, tgtHuruf := 0 },
  { src := { num := 82, suffix := 0 }, tgt := { num := 82, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 82, suffix := 0 }, tgt := { num := 82, suffix := 0 }, tgtAyat := 3, tgtHuruf := 0 },
  { src := { num := 83, suffix := 0 }, tgt := { num := 81, suffix := 0 }, tgtAyat := 3, tgtHuruf := 0 },
  { src := { num := 83, suffix := 0 }, tgt := { num := 82, suffix := 0 }, tgtAyat := 3, tgtHuruf := 0 },
  { src := { num := 83, suffix := 0 }, tgt := { num := 83, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 85, suffix := 0 }, tgt := { num := 85, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 85, suffix := 0 }, tgt := { num := 85, suffix := 0 }, tgtAyat := 5, tgtHuruf := 0 },
  { src := { num := 85, suffix := 0 }, tgt := { num := 85, suffix := 0 }, tgtAyat := 6, tgtHuruf := 0 },
  { src := { num := 86, suffix := 0 }, tgt := { num := 66, suffix := 0 }, tgtAyat := 1, tgtHuruf := 1 },
  { src := { num := 87, suffix := 0 }, tgt := { num := 86, suffix := 0 }, tgtAyat := 0, tgtHuruf := 1 },
  { src := { num := 88, suffix := 0 }, tgt := { num := 86, suffix := 0 }, tgtAyat := 0, tgtHuruf := 4 },
  { src := { num := 89, suffix := 0 }, tgt := { num := 86, suffix := 0 }, tgtAyat := 0, tgtHuruf := 7 },
  { src := { num := 90, suffix := 0 }, tgt := { num := 90, suffix := 0 }, tgtAyat := 1, tgtHuruf := 2 },
  { src := { num := 91, suffix := 0 }, tgt := { num := 66, suffix := 0 }, tgtAyat := 1, tgtHuruf := 2 },
  { src := { num := 92, suffix := 0 }, tgt := { num := 91, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 92, suffix := 0 }, tgt := { num := 92, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 92, suffix := 0 }, tgt := { num := 92, suffix := 0 }, tgtAyat := 2, tgtHuruf := 0 },
  { src := { num := 93, suffix := 0 }, tgt := { num := 93, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 94, suffix := 0 }, tgt := { num := 66, suffix := 0 }, tgtAyat := 1, tgtHuruf := 4 },
  { src := { num := 94, suffix := 0 }, tgt := { num := 81, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 94, suffix := 0 }, tgt := { num := 83, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 94, suffix := 0 }, tgt := { num := 94, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 95, suffix := 0 }, tgt := { num := 95, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 96, suffix := 0 }, tgt := { num := 2, suffix := 0 }, tgtAyat := 2, tgtHuruf := 0 },
  { src := { num := 96, suffix := 0 }, tgt := { num := 96, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 96, suffix := 0 }, tgt := { num := 96, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 96, suffix := 0 }, tgt := { num := 96, suffix := 0 }, tgtAyat := 3, tgtHuruf := 0 },
  { src := { num := 97, suffix := 0 }, tgt := { num := 2, suffix := 0 }, tgtAyat := 2, tgtHuruf := 0 },
  { src := { num := 99, suffix := 0 }, tgt := { num := 99, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 100, suffix := 0 }, tgt := { num := 100, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 100, suffix := 0 }, tgt := { num := 100, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 100, suffix := 0 }, tgt := { num := 100, suffix := 0 }, tgtAyat := 4, tgtHuruf := 0 },
  { src := { num := 100, suffix := 0 }, tgt := { num := 100, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 103, suffix := 0 }, tgt := { num := 38, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 103, suffix := 0 }, tgt := { num := 39, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 103, suffix := 0 }, tgt := { num := 103, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 104, suffix := 0 }, tgt := { num := 51, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 104, suffix := 0 }, tgt := { num := 54, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 105, suffix := 0 }, tgt := { num := 105, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 106, suffix := 0 }, tgt := { num := 106, suffix := 0 }, tgtAyat := 1, tgtHuruf := 3 },
  { src := { num := 110, suffix := 0 }, tgt := { num := 110, suffix := 0 }, tgtAyat := 2, tgtHuruf := 0 },
  { src := { num := 113, suffix := 0 }, tgt := { num := 113, suffix := 0 }, tgtAyat := 1, tgtHuruf := 4 },
  { src := { num := 115, suffix := 0 }, tgt := { num := 114, suffix := 0 }, tgtAyat := 0, tgtHuruf := 1 },
  { src := { num := 116, suffix := 0 }, tgt := { num := 114, suffix := 0 }, tgtAyat := 0, tgtHuruf := 2 },
  { src := { num := 117, suffix := 0 }, tgt := { num := 112, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 117, suffix := 0 }, tgt := { num := 116, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 119, suffix := 0 }, tgt := { num := 118, suffix := 0 }, tgtAyat := 0, tgtHuruf := 1 },
  { src := { num := 120, suffix := 0 }, tgt := { num := 118, suffix := 0 }, tgtAyat := 0, tgtHuruf := 2 },
  { src := { num := 120, suffix := 0 }, tgt := { num := 120, suffix := 0 }, tgtAyat := 1, tgtHuruf := 8 },
  { src := { num := 120, suffix := 0 }, tgt := { num := 120, suffix := 0 }, tgtAyat := 1, tgtHuruf := 1 },
  { src := { num := 122, suffix := 0 }, tgt := { num := 122, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 122, suffix := 0 }, tgt := { num := 122, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 122, suffix := 0 }, tgt := { num := 122, suffix := 0 }, tgtAyat := 3, tgtHuruf := 0 },
  { src := { num := 126, suffix := 0 }, tgt := { num := 126, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 127, suffix := 0 }, tgt := { num := 127, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 128, suffix := 0 }, tgt := { num := 128, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 128, suffix := 0 }, tgt := { num := 128, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 130, suffix := 0 }, tgt := { num := 127, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 130, suffix := 0 }, tgt := { num := 129, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 130, suffix := 0 }, tgt := { num := 130, suffix := 0 }, tgtAyat := 1, tgtHuruf := 3 },
  { src := { num := 131, suffix := 0 }, tgt := { num := 125, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 131, suffix := 0 }, tgt := { num := 130, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 131, suffix := 0 }, tgt := { num := 131, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 132, suffix := 0 }, tgt := { num := 121, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 133, suffix := 0 }, tgt := { num := 132, suffix := 0 }, tgtAyat := 1, tgtHuruf := 4 },
  { src := { num := 133, suffix := 0 }, tgt := { num := 132, suffix := 0 }, tgtAyat := 1, tgtHuruf := 4 },
  { src := { num := 133, suffix := 0 }, tgt := { num := 133, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 135, suffix := 0 }, tgt := { num := 134, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 136, suffix := 0 }, tgt := { num := 136, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 137, suffix := 0 }, tgt := { num := 450, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 137, suffix := 0 }, tgt := { num := 451, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 137, suffix := 0 }, tgt := { num := 452, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 138, suffix := 0 }, tgt := { num := 138, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 142, suffix := 0 }, tgt := { num := 136, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 142, suffix := 0 }, tgt := { num := 101, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 142, suffix := 0 }, tgt := { num := 136, suffix := 0 }, tgtAyat := 1, tgtHuruf := 5 },
  { src := { num := 188, suffix := 0 }, tgt := { num := 188, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 188, suffix := 0 }, tgt := { num := 188, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 188, suffix := 0 }, tgt := { num := 188, suffix := 0 }, tgtAyat := 3, tgtHuruf := 0 },
  { src := { num := 188, suffix := 0 }, tgt := { num := 188, suffix := 0 }, tgtAyat := 3, tgtHuruf := 0 },
  { src := { num := 190, suffix := 0 }, tgt := { num := 190, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 193, suffix := 0 }, tgt := { num := 193, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 194, suffix := 0 }, tgt := { num := 194, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 195, suffix := 0 }, tgt := { num := 195, suffix := 0 }, tgtAyat := 1, tgtHuruf := 2 },
  { src := { num := 196, suffix := 0 }, tgt := { num := 191, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 196, suffix := 0 }, tgt := { num := 194, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 199, suffix := 0 }, tgt := { num := 199, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 203, suffix := 0 }, tgt := { num := 203, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 206, suffix := 0 }, tgt := { num := 205, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 207, suffix := 0 }, tgt := { num := 205, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 208, suffix := 0 }, tgt := { num := 205, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 209, suffix := 0 }, tgt := { num := 197, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 209, suffix := 0 }, tgt := { num := 202, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 209, suffix := 0 }, tgt := { num := 205, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 209, suffix := 0 }, tgt := { num := 206, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 209, suffix := 0 }, tgt := { num := 208, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 209, suffix := 0 }, tgt := { num := 197, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 209, suffix := 0 }, tgt := { num := 202, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 209, suffix := 0 }, tgt := { num := 205, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 209, suffix := 0 }, tgt := { num := 206, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 209, suffix := 0 }, tgt := { num := 208, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 212, suffix := 0 }, tgt := { num := 212, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 212, suffix := 0 }, tgt := { num := 212, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 215, suffix := 0 }, tgt := { num := 210, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 215, suffix := 0 }, tgt := { num := 214, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 216, suffix := 0 }, tgt := { num := 210, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 216, suffix := 0 }, tgt := { num := 212, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 218, suffix := 0 }, tgt := { num := 218, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 220, suffix := 0 }, tgt := { num := 218, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 220, suffix := 0 }, tgt := { num := 219, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 220, suffix := 0 }, tgt := { num := 220, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 223, suffix := 0 }, tgt := { num := 221, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 223, suffix := 0 }, tgt := { num := 222, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 228, suffix := 0 }, tgt := { num := 86, suffix := 0 }, tgtAyat := 0, tgtHuruf := 6 },
  { src := { num := 228, suffix := 0 }, tgt := { num := 228, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 229, suffix := 0 }, tgt := { num := 226, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 229, suffix := 0 }, tgt := { num := 228, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 229, suffix := 0 }, tgt := { num := 229, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 230, suffix := 0 }, tgt := { num := 226, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 230, suffix := 0 }, tgt := { num := 228, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 240, suffix := 0 }, tgt := { num := 240, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 240, suffix := 0 }, tgt := { num := 240, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 240, suffix := 0 }, tgt := { num := 240, suffix := 0 }, tgtAyat := 3, tgtHuruf := 0 },
  { src := { num := 241, suffix := 0 }, tgt := { num := 241, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 241, suffix := 0 }, tgt := { num := 241, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 241, suffix := 0 }, tgt := { num := 241, suffix := 0 }, tgtAyat := 3, tgtHuruf := 0 },
  { src := { num := 243, suffix := 0 }, tgt := { num := 86, suffix := 0 }, tgtAyat := 0, tgtHuruf := 6 },
  { src := { num := 243, suffix := 0 }, tgt := { num := 243, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 248, suffix := 0 }, tgt := { num := 20, suffix := 0 }, tgtAyat := 0, tgtHuruf := 4 },
  { src := { num := 248, suffix := 0 }, tgt := { num := 248, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 248, suffix := 0 }, tgt := { num := 248, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 250, suffix := 0 }, tgt := { num := 86, suffix := 0 }, tgtAyat := 0, tgtHuruf := 6 },
  { src := { num := 250, suffix := 0 }, tgt := { num := 250, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 251, suffix := 0 }, tgt := { num := 86, suffix := 0 }, tgtAyat := 0, tgtHuruf := 6 },
  { src := { num := 251, suffix := 0 }, tgt := { num := 251, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 252, suffix := 0 }, tgt := { num := 252, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 253, suffix := 0 }, tgt := { num := 191, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 253, suffix := 0 }, tgt := { num := 194, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 253, suffix := 0 }, tgt := { num := 205, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 253, suffix := 0 }, tgt := { num := 208, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 253, suffix := 0 }, tgt := { num := 212, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 253, suffix := 0 }, tgt := { num := 308, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 253, suffix := 0 }, tgt := { num := 310, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 254, suffix := 0 }, tgt := { num := 191, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 254, suffix := 0 }, tgt := { num := 198, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 254, suffix := 0 }, tgt := { num := 200, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 254, suffix := 0 }, tgt := { num := 202, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 254, suffix := 0 }, tgt := { num := 205, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 254, suffix := 0 }, tgt := { num := 206, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 254, suffix := 0 }, tgt := { num := 208, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 254, suffix := 0 }, tgt := { num := 211, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 254, suffix := 0 }, tgt := { num := 217, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 254, suffix := 0 }, tgt := { num := 254, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 254, suffix := 0 }, tgt := { num := 254, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 255, suffix := 0 }, tgt := { num := 253, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 255, suffix := 0 }, tgt := { num := 254, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 257, suffix := 0 }, tgt := { num := 257, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 257, suffix := 0 }, tgt := { num := 257, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 257, suffix := 0 }, tgt := { num := 257, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 258, suffix := 0 }, tgt := { num := 31, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 258, suffix := 0 }, tgt := { num := 32, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 258, suffix := 0 }, tgt := { num := 258, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 258, suffix := 0 }, tgt := { num := 258, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 260, suffix := 0 }, tgt := { num := 260, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 260, suffix := 0 }, tgt := { num := 260, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 260, suffix := 0 }, tgt := { num := 260, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 261, suffix := 0 }, tgt := { num := 261, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 262, suffix := 0 }, tgt := { num := 66, suffix := 0 }, tgtAyat := 1, tgtHuruf := 4 },
  { src := { num := 262, suffix := 0 }, tgt := { num := 262, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 262, suffix := 0 }, tgt := { num := 262, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 262, suffix := 0 }, tgt := { num := 262, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 262, suffix := 0 }, tgt := { num := 262, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 274, suffix := 0 }, tgt := { num := 274, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 278, suffix := 0 }, tgt := { num := 278, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 278, suffix := 0 }, tgt := { num := 278, suffix := 0 }, tgtAyat := 2, tgtHuruf := 0 },
  { src := { num := 278, suffix := 0 }, tgt := { num := 278, suffix := 0 }, tgtAyat := 2, tgtHuruf := 0 },
  { src := { num := 280, suffix := 0 }, tgt := { num := 280, suffix := 0 }, tgtAyat := 1, tgtHuruf := 2 },
  { src := { num := 280, suffix := 0 }, tgt := { num := 280, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 282, suffix := 0 }, tgt := { num := 282, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 282, suffix := 0 }, tgt := { num := 282, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 289, suffix := 0 }, tgt := { num := 289, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 289, suffix := 0 }, tgt := { num := 289, suffix := 0 }, tgtAyat := 2, tgtHuruf := 0 },
  { src := { num := 291, suffix := 0 }, tgt := { num := 291, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 292, suffix := 0 }, tgt := { num := 292, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 293, suffix := 0 }, tgt := { num := 293, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 293, suffix := 0 }, tgt := { num := 293, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 293, suffix := 0 }, tgt := { num := 293, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 295, suffix := 0 }, tgt := { num := 295, suffix := 0 }, tgtAyat := 1, tgtHuruf := 1 },
  { src := { num := 295, suffix := 0 }, tgt := { num := 295, suffix := 0 }, tgtAyat := 1, tgtHuruf := 1 },
  { src := { num := 301, suffix := 0 }, tgt := { num := 300, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 301, suffix := 0 }, tgt := { num := 86, suffix := 0 }, tgtAyat := 0, tgtHuruf := 6 },
  { src := { num := 301, suffix := 0 }, tgt := { num := 301, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 307, suffix := 0 }, tgt := { num := 307, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 308, suffix := 0 }, tgt := { num := 308, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 308, suffix := 0 }, tgt := { num := 308, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 309, suffix := 0 }, tgt := { num := 308, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 323, suffix := 0 }, tgt := { num := 323, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 323, suffix := 0 }, tgt := { num := 323, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 324, suffix := 0 }, tgt := { num := 324, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 324, suffix := 0 }, tgt := { num := 324, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 337, suffix := 0 }, tgt := { num := 337, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 337, suffix := 0 }, tgt := { num := 337, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 340, suffix := 0 }, tgt := { num := 340, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 342, suffix := 0 }, tgt := { num := 342, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 342, suffix := 0 }, tgt := { num := 342, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 343, suffix := 0 }, tgt := { num := 343, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 343, suffix := 0 }, tgt := { num := 343, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 346, suffix := 0 }, tgt := { num := 346, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 349, suffix := 0 }, tgt := { num := 347, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 349, suffix := 0 }, tgt := { num := 348, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 350, suffix := 0 }, tgt := { num := 347, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 358, suffix := 0 }, tgt := { num := 358, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 359, suffix := 0 }, tgt := { num := 359, suffix := 0 }, tgtAyat := 1, tgtHuruf := 2 },
  { src := { num := 364, suffix := 0 }, tgt := { num := 364, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 364, suffix := 0 }, tgt := { num := 364, suffix := 0 }, tgtAyat := 2, tgtHuruf := 0 },
  { src := { num := 367, suffix := 0 }, tgt := { num := 289, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 367, suffix := 0 }, tgt := { num := 364, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 367, suffix := 0 }, tgt := { num := 366, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 368, suffix := 0 }, tgt := { num := 20, suffix := 0 }, tgtAyat := 0, tgtHuruf := 2 },
  { src := { num := 368, suffix := 0 }, tgt := { num := 21, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 369, suffix := 0 }, tgt := { num := 20, suffix := 0 }, tgtAyat := 0, tgtHuruf := 2 },
  { src := { num := 369, suffix := 0 }, tgt := { num := 21, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 372, suffix := 0 }, tgt := { num := 372, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 373, suffix := 0 }, tgt := { num := 86, suffix := 0 }, tgtAyat := 0, tgtHuruf := 1 },
  { src := { num := 373, suffix := 0 }, tgt := { num := 373, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 373, suffix := 0 }, tgt := { num := 373, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 375, suffix := 0 }, tgt := { num := 374, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 375, suffix := 0 }, tgt := { num := 374, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 375, suffix := 0 }, tgt := { num := 374, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 378, suffix := 0 }, tgt := { num := 375, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 378, suffix := 0 }, tgt := { num := 377, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 381, suffix := 0 }, tgt := { num := 374, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 381, suffix := 0 }, tgt := { num := 377, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 381, suffix := 0 }, tgt := { num := 86, suffix := 0 }, tgtAyat := 0, tgtHuruf := 1 },
  { src := { num := 381, suffix := 0 }, tgt := { num := 381, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 384, suffix := 0 }, tgt := { num := 66, suffix := 0 }, tgtAyat := 1, tgtHuruf := 3 },
  { src := { num := 384, suffix := 0 }, tgt := { num := 384, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 385, suffix := 0 }, tgt := { num := 66, suffix := 0 }, tgtAyat := 1, tgtHuruf := 3 },
  { src := { num := 385, suffix := 0 }, tgt := { num := 385, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 386, suffix := 0 }, tgt := { num := 66, suffix := 0 }, tgtAyat := 1, tgtHuruf := 3 },
  { src := { num := 386, suffix := 0 }, tgt := { num := 386, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 387, suffix := 0 }, tgt := { num := 66, suffix := 0 }, tgtAyat := 1, tgtHuruf := 3 },
  { src := { num := 387, suffix := 0 }, tgt := { num := 387, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 388, suffix := 0 }, tgt := { num := 384, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 388, suffix := 0 }, tgt := { num := 385, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 388, suffix := 0 }, tgt := { num := 66, suffix := 0 }, tgtAyat := 1, tgtHuruf := 4 },
  { src := { num := 388, suffix := 0 }, tgt := { num := 388, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 388, suffix := 0 }, tgt := { num := 388, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 389, suffix := 0 }, tgt := { num := 382, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 389, suffix := 0 }, tgt := { num := 384, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 389, suffix := 0 }, tgt := { num := 385, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 389, suffix := 0 }, tgt := { num := 388, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 390, suffix := 0 }, tgt := { num := 382, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 390, suffix := 0 }, tgt := { num := 390, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 392, suffix := 0 }, tgt := { num := 392, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 392, suffix := 0 }, tgt := { num := 392, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 393, suffix := 0 }, tgt := { num := 392, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 393, suffix := 0 }, tgt := { num := 393, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 395, suffix := 0 }, tgt := { num := 395, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 395, suffix := 0 }, tgt := { num := 395, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 398, suffix := 0 }, tgt := { num := 398, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 402, suffix := 0 }, tgt := { num := 402, suffix := 0 }, tgtAyat := 1, tgtHuruf := 1 },
  { src := { num := 405, suffix := 0 }, tgt := { num := 403, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 405, suffix := 0 }, tgt := { num := 86, suffix := 0 }, tgtAyat := 0, tgtHuruf := 4 },
  { src := { num := 407, suffix := 0 }, tgt := { num := 407, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 410, suffix := 0 }, tgt := { num := 408, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 410, suffix := 0 }, tgt := { num := 409, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 410, suffix := 0 }, tgt := { num := 410, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 411, suffix := 0 }, tgt := { num := 25, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 411, suffix := 0 }, tgt := { num := 26, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 411, suffix := 0 }, tgt := { num := 30, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 411, suffix := 0 }, tgt := { num := 411, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 411, suffix := 0 }, tgt := { num := 411, suffix := 0 }, tgtAyat := 2, tgtHuruf := 0 },
  { src := { num := 412, suffix := 0 }, tgt := { num := 25, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 412, suffix := 0 }, tgt := { num := 26, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 412, suffix := 0 }, tgt := { num := 30, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 412, suffix := 0 }, tgt := { num := 412, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 412, suffix := 0 }, tgt := { num := 412, suffix := 0 }, tgtAyat := 2, tgtHuruf := 0 },
  { src := { num := 416, suffix := 0 }, tgt := { num := 414, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 416, suffix := 0 }, tgt := { num := 415, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 416, suffix := 0 }, tgt := { num := 414, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 416, suffix := 0 }, tgt := { num := 415, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 419, suffix := 0 }, tgt := { num := 419, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 421, suffix := 0 }, tgt := { num := 419, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 421, suffix := 0 }, tgt := { num := 420, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 422, suffix := 0 }, tgt := { num := 422, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 423, suffix := 0 }, tgt := { num := 414, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 423, suffix := 0 }, tgt := { num := 422, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 424, suffix := 0 }, tgt := { num := 86, suffix := 0 }, tgtAyat := 0, tgtHuruf := 6 },
  { src := { num := 424, suffix := 0 }, tgt := { num := 424, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 424, suffix := 0 }, tgt := { num := 424, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 425, suffix := 0 }, tgt := { num := 425, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 426, suffix := 0 }, tgt := { num := 86, suffix := 0 }, tgtAyat := 0, tgtHuruf := 6 },
  { src := { num := 426, suffix := 0 }, tgt := { num := 426, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 428, suffix := 0 }, tgt := { num := 428, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 428, suffix := 0 }, tgt := { num := 428, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 429, suffix := 0 }, tgt := { num := 429, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 429, suffix := 0 }, tgt := { num := 429, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 429, suffix := 0 }, tgt := { num := 429, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 430, suffix := 0 }, tgt := { num := 429, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 431, suffix := 0 }, tgt := { num := 428, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 431, suffix := 0 }, tgt := { num := 429, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 431, suffix := 0 }, tgt := { num := 86, suffix := 0 }, tgtAyat := 0, tgtHuruf := 4 },
  { src := { num := 433, suffix := 0 }, tgt := { num := 433, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 433, suffix := 0 }, tgt := { num := 433, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 434, suffix := 0 }, tgt := { num := 433, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 434, suffix := 0 }, tgt := { num := 434, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 434, suffix := 0 }, tgt := { num := 434, suffix := 0 }, tgtAyat := 2, tgtHuruf := 0 },
  { src := { num := 435, suffix := 0 }, tgt := { num := 434, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 437, suffix := 0 }, tgt := { num := 86, suffix := 0 }, tgtAyat := 0, tgtHuruf := 1 },
  { src := { num := 437, suffix := 0 }, tgt := { num := 437, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 439, suffix := 0 }, tgt := { num := 86, suffix := 0 }, tgtAyat := 0, tgtHuruf := 6 },
  { src := { num := 439, suffix := 0 }, tgt := { num := 439, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 439, suffix := 0 }, tgt := { num := 439, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 440, suffix := 0 }, tgt := { num := 433, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 440, suffix := 0 }, tgt := { num := 434, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 440, suffix := 0 }, tgt := { num := 436, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 440, suffix := 0 }, tgt := { num := 438, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 441, suffix := 0 }, tgt := { num := 433, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 441, suffix := 0 }, tgt := { num := 439, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 441, suffix := 0 }, tgt := { num := 433, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 441, suffix := 0 }, tgt := { num := 434, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 441, suffix := 0 }, tgt := { num := 436, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 442, suffix := 0 }, tgt := { num := 434, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 442, suffix := 0 }, tgt := { num := 436, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 442, suffix := 0 }, tgt := { num := 439, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 442, suffix := 0 }, tgt := { num := 86, suffix := 0 }, tgtAyat := 0, tgtHuruf := 1 },
  { src := { num := 443, suffix := 0 }, tgt := { num := 443, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 444, suffix := 0 }, tgt := { num := 444, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 445, suffix := 0 }, tgt := { num := 443, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 445, suffix := 0 }, tgt := { num := 444, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 445, suffix := 0 }, tgt := { num := 86, suffix := 0 }, tgtAyat := 0, tgtHuruf := 1 },
  { src := { num := 446, suffix := 0 }, tgt := { num := 446, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 446, suffix := 0 }, tgt := { num := 446, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 446, suffix := 0 }, tgt := { num := 446, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 447, suffix := 0 }, tgt := { num := 447, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 447, suffix := 0 }, tgt := { num := 447, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 448, suffix := 0 }, tgt := { num := 448, suffix := 0 }, tgtAyat := 1, tgtHuruf := 2 },
  { src := { num := 449, suffix := 0 }, tgt := { num := 449, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 452, suffix := 0 }, tgt := { num := 452, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 453, suffix := 0 }, tgt := { num := 453, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 454, suffix := 0 }, tgt := { num := 454, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 454, suffix := 0 }, tgt := { num := 454, suffix := 0 }, tgtAyat := 2, tgtHuruf := 0 },
  { src := { num := 455, suffix := 0 }, tgt := { num := 455, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 456, suffix := 0 }, tgt := { num := 446, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 456, suffix := 0 }, tgt := { num := 450, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 456, suffix := 0 }, tgt := { num := 455, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 456, suffix := 0 }, tgt := { num := 86, suffix := 0 }, tgtAyat := 0, tgtHuruf := 1 },
  { src := { num := 458, suffix := 0 }, tgt := { num := 458, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 460, suffix := 0 }, tgt := { num := 458, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 460, suffix := 0 }, tgt := { num := 459, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 460, suffix := 0 }, tgt := { num := 460, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 463, suffix := 0 }, tgt := { num := 463, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 464, suffix := 0 }, tgt := { num := 464, suffix := 0 }, tgtAyat := 1, tgtHuruf := 1 },
  { src := { num := 464, suffix := 0 }, tgt := { num := 464, suffix := 0 }, tgtAyat := 1, tgtHuruf := 2 },
  { src := { num := 465, suffix := 0 }, tgt := { num := 464, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 465, suffix := 0 }, tgt := { num := 86, suffix := 0 }, tgtAyat := 0, tgtHuruf := 1 },
  { src := { num := 465, suffix := 0 }, tgt := { num := 463, suffix := 0 }, tgtAyat := 2, tgtHuruf := 0 },
  { src := { num := 465, suffix := 0 }, tgt := { num := 465, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 466, suffix := 0 }, tgt := { num := 466, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 466, suffix := 0 }, tgt := { num := 466, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 466, suffix := 0 }, tgt := { num := 466, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 466, suffix := 0 }, tgt := { num := 466, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 467, suffix := 0 }, tgt := { num := 467, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 467, suffix := 0 }, tgt := { num := 467, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 468, suffix := 0 }, tgt := { num := 468, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 469, suffix := 0 }, tgt := { num := 469, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 470, suffix := 0 }, tgt := { num := 466, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 470, suffix := 0 }, tgt := { num := 469, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 471, suffix := 0 }, tgt := { num := 467, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 471, suffix := 0 }, tgt := { num := 470, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 471, suffix := 0 }, tgt := { num := 471, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 471, suffix := 0 }, tgt := { num := 471, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 473, suffix := 0 }, tgt := { num := 473, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 473, suffix := 0 }, tgt := { num := 473, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 473, suffix := 0 }, tgt := { num := 473, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 473, suffix := 0 }, tgt := { num := 473, suffix := 0 }, tgtAyat := 4, tgtHuruf := 0 },
  { src := { num := 473, suffix := 0 }, tgt := { num := 473, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 473, suffix := 0 }, tgt := { num := 473, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 473, suffix := 0 }, tgt := { num := 473, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 473, suffix := 0 }, tgt := { num := 473, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 473, suffix := 0 }, tgt := { num := 473, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 473, suffix := 0 }, tgt := { num := 473, suffix := 0 }, tgtAyat := 4, tgtHuruf := 0 },
  { src := { num := 473, suffix := 0 }, tgt := { num := 473, suffix := 0 }, tgtAyat := 4, tgtHuruf := 0 },
  { src := { num := 473, suffix := 0 }, tgt := { num := 473, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 473, suffix := 0 }, tgt := { num := 473, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 475, suffix := 0 }, tgt := { num := 474, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 475, suffix := 0 }, tgt := { num := 66, suffix := 0 }, tgtAyat := 1, tgtHuruf := 3 },
  { src := { num := 475, suffix := 0 }, tgt := { num := 86, suffix := 0 }, tgtAyat := 0, tgtHuruf := 6 },
  { src := { num := 475, suffix := 0 }, tgt := { num := 475, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 477, suffix := 0 }, tgt := { num := 477, suffix := 0 }, tgtAyat := 1, tgtHuruf := 5 },
  { src := { num := 477, suffix := 0 }, tgt := { num := 477, suffix := 0 }, tgtAyat := 1, tgtHuruf := 6 },
  { src := { num := 478, suffix := 0 }, tgt := { num := 476, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 478, suffix := 0 }, tgt := { num := 477, suffix := 0 }, tgtAyat := 1, tgtHuruf := 6 },
  { src := { num := 479, suffix := 0 }, tgt := { num := 479, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 479, suffix := 0 }, tgt := { num := 479, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 479, suffix := 0 }, tgt := { num := 479, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 479, suffix := 0 }, tgt := { num := 479, suffix := 0 }, tgtAyat := 2, tgtHuruf := 1 },
  { src := { num := 480, suffix := 0 }, tgt := { num := 476, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 480, suffix := 0 }, tgt := { num := 479, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 480, suffix := 0 }, tgt := { num := 86, suffix := 0 }, tgtAyat := 0, tgtHuruf := 1 },
  { src := { num := 481, suffix := 0 }, tgt := { num := 476, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 481, suffix := 0 }, tgt := { num := 479, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 481, suffix := 0 }, tgt := { num := 481, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 482, suffix := 0 }, tgt := { num := 479, suffix := 0 }, tgtAyat := 2, tgtHuruf := 0 },
  { src := { num := 482, suffix := 0 }, tgt := { num := 482, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 483, suffix := 0 }, tgt := { num := 483, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 484, suffix := 0 }, tgt := { num := 481, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 484, suffix := 0 }, tgt := { num := 482, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 484, suffix := 0 }, tgt := { num := 483, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 485, suffix := 0 }, tgt := { num := 482, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 485, suffix := 0 }, tgt := { num := 483, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 485, suffix := 0 }, tgt := { num := 86, suffix := 0 }, tgtAyat := 0, tgtHuruf := 1 },
  { src := { num := 487, suffix := 0 }, tgt := { num := 486, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 488, suffix := 0 }, tgt := { num := 486, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 489, suffix := 0 }, tgt := { num := 486, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 490, suffix := 0 }, tgt := { num := 481, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 490, suffix := 0 }, tgt := { num := 486, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 490, suffix := 0 }, tgt := { num := 489, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 491, suffix := 0 }, tgt := { num := 486, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 491, suffix := 0 }, tgt := { num := 488, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 491, suffix := 0 }, tgt := { num := 489, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 491, suffix := 0 }, tgt := { num := 66, suffix := 0 }, tgtAyat := 1, tgtHuruf := 3 },
  { src := { num := 491, suffix := 0 }, tgt := { num := 86, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 491, suffix := 0 }, tgt := { num := 86, suffix := 0 }, tgtAyat := 0, tgtHuruf := 6 },
  { src := { num := 491, suffix := 0 }, tgt := { num := 491, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 494, suffix := 0 }, tgt := { num := 492, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 494, suffix := 0 }, tgt := { num := 493, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 503, suffix := 0 }, tgt := { num := 503, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 503, suffix := 0 }, tgt := { num := 503, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 510, suffix := 0 }, tgt := { num := 481, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 510, suffix := 0 }, tgt := { num := 492, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 510, suffix := 0 }, tgt := { num := 509, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 510, suffix := 0 }, tgt := { num := 509, suffix := 0 }, tgtAyat := 0, tgtHuruf := 2 },
  { src := { num := 512, suffix := 0 }, tgt := { num := 511, suffix := 0 }, tgtAyat := 0, tgtHuruf := 3 },
  { src := { num := 513, suffix := 0 }, tgt := { num := 511, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 513, suffix := 0 }, tgt := { num := 512, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 517, suffix := 0 }, tgt := { num := 512, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 518, suffix := 0 }, tgt := { num := 516, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 520, suffix := 0 }, tgt := { num := 481, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 520, suffix := 0 }, tgt := { num := 520, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 521, suffix := 0 }, tgt := { num := 521, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 526, suffix := 0 }, tgt := { num := 481, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 526, suffix := 0 }, tgt := { num := 521, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 526, suffix := 0 }, tgt := { num := 525, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 528, suffix := 0 }, tgt := { num := 528, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 531, suffix := 0 }, tgt := { num := 531, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 532, suffix := 0 }, tgt := { num := 532, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 538, suffix := 0 }, tgt := { num := 537, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 539, suffix := 0 }, tgt := { num := 539, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 543, suffix := 0 }, tgt := { num := 543, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 544, suffix := 0 }, tgt := { num := 542, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 544, suffix := 0 }, tgt := { num := 543, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 545, suffix := 0 }, tgt := { num := 542, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 545, suffix := 0 }, tgt := { num := 543, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 545, suffix := 0 }, tgt := { num := 542, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 545, suffix := 0 }, tgt := { num := 543, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 546, suffix := 0 }, tgt := { num := 542, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 546, suffix := 0 }, tgt := { num := 543, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 546, suffix := 0 }, tgt := { num := 546, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 553, suffix := 0 }, tgt := { num := 553, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 554, suffix := 0 }, tgt := { num := 553, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 554, suffix := 0 }, tgt := { num := 554, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 556, suffix := 0 }, tgt := { num := 556, suffix := 0 }, tgtAyat := 1, tgtHuruf := 3 },
  { src := { num := 557, suffix := 0 }, tgt := { num := 547, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 557, suffix := 0 }, tgt := { num := 553, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 557, suffix := 0 }, tgt := { num := 556, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 559, suffix := 0 }, tgt := { num := 542, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 559, suffix := 0 }, tgt := { num := 543, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 560, suffix := 0 }, tgt := { num := 542, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 560, suffix := 0 }, tgt := { num := 543, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 562, suffix := 0 }, tgt := { num := 562, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 569, suffix := 0 }, tgt := { num := 569, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 574, suffix := 0 }, tgt := { num := 574, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 575, suffix := 0 }, tgt := { num := 575, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 575, suffix := 0 }, tgt := { num := 575, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 576, suffix := 0 }, tgt := { num := 576, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 576, suffix := 0 }, tgt := { num := 576, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 577, suffix := 0 }, tgt := { num := 577, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 577, suffix := 0 }, tgt := { num := 577, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 577, suffix := 0 }, tgt := { num := 577, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 578, suffix := 0 }, tgt := { num := 578, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 578, suffix := 0 }, tgt := { num := 578, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 578, suffix := 0 }, tgt := { num := 578, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 579, suffix := 0 }, tgt := { num := 579, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 580, suffix := 0 }, tgt := { num := 579, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 580, suffix := 0 }, tgt := { num := 580, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 584, suffix := 0 }, tgt := { num := 584, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 584, suffix := 0 }, tgt := { num := 584, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 588, suffix := 0 }, tgt := { num := 586, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 588, suffix := 0 }, tgt := { num := 587, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 588, suffix := 0 }, tgt := { num := 588, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 589, suffix := 0 }, tgt := { num := 589, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 589, suffix := 0 }, tgt := { num := 589, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 590, suffix := 0 }, tgt := { num := 590, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 590, suffix := 0 }, tgt := { num := 590, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 592, suffix := 0 }, tgt := { num := 86, suffix := 0 }, tgtAyat := 0, tgtHuruf := 1 },
  { src := { num := 592, suffix := 0 }, tgt := { num := 592, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 593, suffix := 0 }, tgt := { num := 591, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 596, suffix := 0 }, tgt := { num := 594, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 596, suffix := 0 }, tgt := { num := 595, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 597, suffix := 0 }, tgt := { num := 66, suffix := 0 }, tgtAyat := 1, tgtHuruf := 6 },
  { src := { num := 597, suffix := 0 }, tgt := { num := 597, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 605, suffix := 0 }, tgt := { num := 605, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 606, suffix := 0 }, tgt := { num := 606, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 607, suffix := 0 }, tgt := { num := 607, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 607, suffix := 0 }, tgt := { num := 607, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 609, suffix := 0 }, tgt := { num := 609, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 610, suffix := 0 }, tgt := { num := 610, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 613, suffix := 0 }, tgt := { num := 613, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 615, suffix := 0 }, tgt := { num := 615, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 306, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 307, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 603, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 604, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 605, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 606, suffix := 0 }, tgtAyat := 2, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 606, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 598, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 599, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 600, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 601, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 407, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 441, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 243, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 332, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 258, suffix := 0 }, tgtAyat := 2, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 244, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 245, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 234, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 235, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 236, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 237, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 238, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 239, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 345, suffix := 0 }, tgtAyat := 0, tgtHuruf := 1 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 463, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 464, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 465, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 345, suffix := 0 }, tgtAyat := 0, tgtHuruf := 2 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 609, suffix := 0 }, tgtAyat := 1, tgtHuruf := 1 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 609, suffix := 0 }, tgtAyat := 2, tgtHuruf := 1 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 610, suffix := 0 }, tgtAyat := 1, tgtHuruf := 1 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 610, suffix := 0 }, tgtAyat := 2, tgtHuruf := 1 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 609, suffix := 0 }, tgtAyat := 1, tgtHuruf := 2 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 609, suffix := 0 }, tgtAyat := 2, tgtHuruf := 2 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 610, suffix := 0 }, tgtAyat := 1, tgtHuruf := 2 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 610, suffix := 0 }, tgtAyat := 2, tgtHuruf := 2 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 609, suffix := 0 }, tgtAyat := 1, tgtHuruf := 3 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 609, suffix := 0 }, tgtAyat := 2, tgtHuruf := 3 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 610, suffix := 0 }, tgtAyat := 1, tgtHuruf := 3 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 610, suffix := 0 }, tgtAyat := 2, tgtHuruf := 3 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 607, suffix := 0 }, tgtAyat := 2, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 607, suffix := 0 }, tgtAyat := 1, tgtHuruf := 1 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 607, suffix := 0 }, tgtAyat := 1, tgtHuruf := 2 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 607, suffix := 0 }, tgtAyat := 1, tgtHuruf := 3 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 608, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 457, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 398, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 374, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 375, suffix := 0 }, tgtAyat := 0, tgtHuruf := 2 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 375, suffix := 0 }, tgtAyat := 0, tgtHuruf := 1 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 375, suffix := 0 }, tgtAyat := 0, tgtHuruf := 2 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 295, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 296, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 297, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 299, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 622, suffix := 0 }, tgtAyat := 1, tgtHuruf := 3 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 622, suffix := 0 }, tgtAyat := 1, tgtHuruf := 8 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 622, suffix := 0 }, tgtAyat := 1, tgtHuruf := 12 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 622, suffix := 0 }, tgtAyat := 1, tgtHuruf := 13 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 622, suffix := 0 }, tgtAyat := 1, tgtHuruf := 14 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 622, suffix := 0 }, tgtAyat := 1, tgtHuruf := 15 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 622, suffix := 0 }, tgtAyat := 1, tgtHuruf := 16 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 622, suffix := 0 }, tgtAyat := 1, tgtHuruf := 17 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 622, suffix := 0 }, tgtAyat := 1, tgtHuruf := 18 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 622, suffix := 0 }, tgtAyat := 1, tgtHuruf := 19 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 622, suffix := 0 }, tgtAyat := 1, tgtHuruf := 20 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 622, suffix := 0 }, tgtAyat := 1, tgtHuruf := 21 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 622, suffix := 0 }, tgtAyat := 1, tgtHuruf := 22 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 622, suffix := 0 }, tgtAyat := 1, tgtHuruf := 23 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 622, suffix := 0 }, tgtAyat := 1, tgtHuruf := 24 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 622, suffix := 0 }, tgtAyat := 1, tgtHuruf := 25 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 622, suffix := 0 }, tgtAyat := 1, tgtHuruf := 26 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 622, suffix := 0 }, tgtAyat := 1, tgtHuruf := 27 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 622, suffix := 0 }, tgtAyat := 1, tgtHuruf := 54 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 622, suffix := 0 }, tgtAyat := 1, tgtHuruf := 81 }
]

def edgesPost2026 : List RefEdge := [
  { src := { num := 2, suffix := 0 }, tgt := { num := 1, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 2, suffix := 0 }, tgt := { num := 2, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 3, suffix := 0 }, tgt := { num := 3, suffix := 0 }, tgtAyat := 2, tgtHuruf := 0 },
  { src := { num := 3, suffix := 0 }, tgt := { num := 3, suffix := 0 }, tgtAyat := 4, tgtHuruf := 0 },
  { src := { num := 3, suffix := 0 }, tgt := { num := 3, suffix := 0 }, tgtAyat := 3, tgtHuruf := 0 },
  { src := { num := 8, suffix := 0 }, tgt := { num := 8, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 8, suffix := 0 }, tgt := { num := 8, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 8, suffix := 0 }, tgt := { num := 8, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 9, suffix := 0 }, tgt := { num := 4, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 9, suffix := 0 }, tgt := { num := 8, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 16, suffix := 0 }, tgt := { num := 15, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 17, suffix := 0 }, tgt := { num := 17, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 18, suffix := 0 }, tgt := { num := 17, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 18, suffix := 0 }, tgt := { num := 18, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 21, suffix := 0 }, tgt := { num := 21, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 22, suffix := 0 }, tgt := { num := 20, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 22, suffix := 0 }, tgt := { num := 21, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 23, suffix := 0 }, tgt := { num := 23, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 23, suffix := 0 }, tgt := { num := 23, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 25, suffix := 0 }, tgt := { num := 25, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 25, suffix := 0 }, tgt := { num := 25, suffix := 0 }, tgtAyat := 2, tgtHuruf := 0 },
  { src := { num := 25, suffix := 0 }, tgt := { num := 25, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 26, suffix := 0 }, tgt := { num := 26, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 26, suffix := 0 }, tgt := { num := 26, suffix := 0 }, tgtAyat := 2, tgtHuruf := 0 },
  { src := { num := 28, suffix := 0 }, tgt := { num := 28, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 29, suffix := 0 }, tgt := { num := 29, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 35, suffix := 0 }, tgt := { num := 12, suffix := 0 }, tgtAyat := 2, tgtHuruf := 0 },
  { src := { num := 45, suffix := 0 }, tgt := { num := 45, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 47, suffix := 0 }, tgt := { num := 46, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 48, suffix := 0 }, tgt := { num := 46, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 48, suffix := 0 }, tgt := { num := 47, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 49, suffix := 0 }, tgt := { num := 48, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 49, suffix := 0 }, tgt := { num := 49, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 53, suffix := 0 }, tgt := { num := 53, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 59, suffix := 0 }, tgt := { num := 58, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 60, suffix := 0 }, tgt := { num := 60, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 61, suffix := 0 }, tgt := { num := 61, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 62, suffix := 0 }, tgt := { num := 62, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 65, suffix := 0 }, tgt := { num := 64, suffix := 0 }, tgtAyat := 0, tgtHuruf := 1 },
  { src := { num := 65, suffix := 0 }, tgt := { num := 65, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 66, suffix := 0 }, tgt := { num := 64, suffix := 0 }, tgtAyat := 0, tgtHuruf := 2 },
  { src := { num := 66, suffix := 0 }, tgt := { num := 66, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 66, suffix := 0 }, tgt := { num := 66, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 66, suffix := 0 }, tgt := { num := 66, suffix := 0 }, tgtAyat := 1, tgtHuruf := 6 },
  { src := { num := 67, suffix := 0 }, tgt := { num := 64, suffix := 0 }, tgtAyat := 0, tgtHuruf := 3 },
  { src := { num := 69, suffix := 0 }, tgt := { num := 69, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 70, suffix := 0 }, tgt := { num := 51, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 70, suffix := 0 }, tgt := { num := 54, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 70, suffix := 0 }, tgt := { num := 70, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 71, suffix := 0 }, tgt := { num := 51, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 71, suffix := 0 }, tgt := { num := 54, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 71, suffix := 0 }, tgt := { num := 71, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 71, suffix := 0 }, tgt := { num := 71, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 71, suffix := 0 }, tgt := { num := 71, suffix := 0 }, tgtAyat := 2, tgtHuruf := 3 },
  { src := { num := 72, suffix := 0 }, tgt := { num := 72, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 72, suffix := 0 }, tgt := { num := 72, suffix := 0 }, tgtAyat := 3, tgtHuruf := 0 },
  { src := { num := 72, suffix := 0 }, tgt := { num := 72, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 73, suffix := 0 }, tgt := { num := 72, suffix := 0 }, tgtAyat := 3, tgtHuruf := 0 },
  { src := { num := 73, suffix := 0 }, tgt := { num := 73, suffix := 0 }, tgtAyat := 1, tgtHuruf := 2 },
  { src := { num := 73, suffix := 0 }, tgt := { num := 73, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 73, suffix := 0 }, tgt := { num := 73, suffix := 0 }, tgtAyat := 3, tgtHuruf := 0 },
  { src := { num := 73, suffix := 0 }, tgt := { num := 73, suffix := 0 }, tgtAyat := 4, tgtHuruf := 0 },
  { src := { num := 74, suffix := 0 }, tgt := { num := 74, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 74, suffix := 0 }, tgt := { num := 74, suffix := 0 }, tgtAyat := 2, tgtHuruf := 0 },
  { src := { num := 75, suffix := 0 }, tgt := { num := 51, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 75, suffix := 0 }, tgt := { num := 54, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 75, suffix := 0 }, tgt := { num := 70, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 76, suffix := 0 }, tgt := { num := 75, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 76, suffix := 0 }, tgt := { num := 76, suffix := 0 }, tgtAyat := 2, tgtHuruf := 0 },
  { src := { num := 76, suffix := 0 }, tgt := { num := 76, suffix := 0 }, tgtAyat := 2, tgtHuruf := 0 },
  { src := { num := 76, suffix := 0 }, tgt := { num := 76, suffix := 0 }, tgtAyat := 4, tgtHuruf := 0 },
  { src := { num := 80, suffix := 0 }, tgt := { num := 80, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 81, suffix := 0 }, tgt := { num := 81, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 81, suffix := 0 }, tgt := { num := 81, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 82, suffix := 0 }, tgt := { num := 81, suffix := 0 }, tgtAyat := 3, tgtHuruf := 0 },
  { src := { num := 82, suffix := 0 }, tgt := { num := 82, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 82, suffix := 0 }, tgt := { num := 82, suffix := 0 }, tgtAyat := 2, tgtHuruf := 0 },
  { src := { num := 83, suffix := 0 }, tgt := { num := 82, suffix := 0 }, tgtAyat := 3, tgtHuruf := 0 },
  { src := { num := 85, suffix := 0 }, tgt := { num := 85, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 85, suffix := 0 }, tgt := { num := 85, suffix := 0 }, tgtAyat := 5, tgtHuruf := 0 },
  { src := { num := 85, suffix := 0 }, tgt := { num := 85, suffix := 0 }, tgtAyat := 6, tgtHuruf := 0 },
  { src := { num := 86, suffix := 0 }, tgt := { num := 66, suffix := 0 }, tgtAyat := 1, tgtHuruf := 1 },
  { src := { num := 87, suffix := 0 }, tgt := { num := 86, suffix := 0 }, tgtAyat := 0, tgtHuruf := 1 },
  { src := { num := 88, suffix := 0 }, tgt := { num := 86, suffix := 0 }, tgtAyat := 0, tgtHuruf := 4 },
  { src := { num := 89, suffix := 0 }, tgt := { num := 86, suffix := 0 }, tgtAyat := 0, tgtHuruf := 7 },
  { src := { num := 90, suffix := 0 }, tgt := { num := 90, suffix := 0 }, tgtAyat := 1, tgtHuruf := 2 },
  { src := { num := 91, suffix := 0 }, tgt := { num := 66, suffix := 0 }, tgtAyat := 1, tgtHuruf := 2 },
  { src := { num := 92, suffix := 0 }, tgt := { num := 91, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 92, suffix := 0 }, tgt := { num := 92, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 92, suffix := 0 }, tgt := { num := 92, suffix := 0 }, tgtAyat := 2, tgtHuruf := 0 },
  { src := { num := 93, suffix := 0 }, tgt := { num := 93, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 94, suffix := 0 }, tgt := { num := 66, suffix := 0 }, tgtAyat := 1, tgtHuruf := 4 },
  { src := { num := 94, suffix := 0 }, tgt := { num := 81, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 94, suffix := 0 }, tgt := { num := 83, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 94, suffix := 0 }, tgt := { num := 94, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 95, suffix := 0 }, tgt := { num := 95, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 96, suffix := 0 }, tgt := { num := 2, suffix := 0 }, tgtAyat := 2, tgtHuruf := 0 },
  { src := { num := 96, suffix := 0 }, tgt := { num := 96, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 96, suffix := 0 }, tgt := { num := 96, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 96, suffix := 0 }, tgt := { num := 96, suffix := 0 }, tgtAyat := 3, tgtHuruf := 0 },
  { src := { num := 97, suffix := 0 }, tgt := { num := 2, suffix := 0 }, tgtAyat := 2, tgtHuruf := 0 },
  { src := { num := 99, suffix := 0 }, tgt := { num := 99, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 100, suffix := 0 }, tgt := { num := 99, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 100, suffix := 0 }, tgt := { num := 100, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 100, suffix := 0 }, tgt := { num := 100, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 103, suffix := 0 }, tgt := { num := 38, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 103, suffix := 0 }, tgt := { num := 39, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 103, suffix := 0 }, tgt := { num := 103, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 103, suffix := 0 }, tgt := { num := 103, suffix := 0 }, tgtAyat := 2, tgtHuruf := 0 },
  { src := { num := 103, suffix := 0 }, tgt := { num := 103, suffix := 0 }, tgtAyat := 3, tgtHuruf := 0 },
  { src := { num := 103, suffix := 0 }, tgt := { num := 103, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 104, suffix := 0 }, tgt := { num := 51, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 104, suffix := 0 }, tgt := { num := 54, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 105, suffix := 0 }, tgt := { num := 105, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 106, suffix := 0 }, tgt := { num := 106, suffix := 0 }, tgtAyat := 1, tgtHuruf := 3 },
  { src := { num := 110, suffix := 0 }, tgt := { num := 110, suffix := 0 }, tgtAyat := 2, tgtHuruf := 0 },
  { src := { num := 113, suffix := 0 }, tgt := { num := 113, suffix := 0 }, tgtAyat := 1, tgtHuruf := 4 },
  { src := { num := 115, suffix := 0 }, tgt := { num := 114, suffix := 0 }, tgtAyat := 0, tgtHuruf := 1 },
  { src := { num := 116, suffix := 0 }, tgt := { num := 114, suffix := 0 }, tgtAyat := 0, tgtHuruf := 2 },
  { src := { num := 117, suffix := 0 }, tgt := { num := 112, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 117, suffix := 0 }, tgt := { num := 116, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 119, suffix := 0 }, tgt := { num := 118, suffix := 0 }, tgtAyat := 0, tgtHuruf := 1 },
  { src := { num := 120, suffix := 0 }, tgt := { num := 118, suffix := 0 }, tgtAyat := 0, tgtHuruf := 2 },
  { src := { num := 120, suffix := 0 }, tgt := { num := 92, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 120, suffix := 0 }, tgt := { num := 93, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 120, suffix := 0 }, tgt := { num := 120, suffix := 0 }, tgtAyat := 1, tgtHuruf := 8 },
  { src := { num := 120, suffix := 0 }, tgt := { num := 120, suffix := 0 }, tgtAyat := 1, tgtHuruf := 1 },
  { src := { num := 120, suffix := 0 }, tgt := { num := 120, suffix := 0 }, tgtAyat := 1, tgtHuruf := 6 },
  { src := { num := 120, suffix := 0 }, tgt := { num := 120, suffix := 0 }, tgtAyat := 1, tgtHuruf := 7 },
  { src := { num := 120, suffix := 0 }, tgt := { num := 120, suffix := 0 }, tgtAyat := 1, tgtHuruf := 4 },
  { src := { num := 120, suffix := 0 }, tgt := { num := 120, suffix := 0 }, tgtAyat := 1, tgtHuruf := 4 },
  { src := { num := 120, suffix := 0 }, tgt := { num := 120, suffix := 0 }, tgtAyat := 7, tgtHuruf := 0 },
  { src := { num := 122, suffix := 0 }, tgt := { num := 122, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 122, suffix := 0 }, tgt := { num := 122, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 122, suffix := 0 }, tgt := { num := 122, suffix := 0 }, tgtAyat := 3, tgtHuruf := 0 },
  { src := { num := 126, suffix := 0 }, tgt := { num := 126, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 127, suffix := 0 }, tgt := { num := 127, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 128, suffix := 0 }, tgt := { num := 128, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 128, suffix := 0 }, tgt := { num := 128, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 130, suffix := 0 }, tgt := { num := 127, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 130, suffix := 0 }, tgt := { num := 129, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 130, suffix := 0 }, tgt := { num := 130, suffix := 0 }, tgtAyat := 1, tgtHuruf := 3 },
  { src := { num := 131, suffix := 0 }, tgt := { num := 125, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 131, suffix := 0 }, tgt := { num := 130, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 131, suffix := 0 }, tgt := { num := 131, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 133, suffix := 0 }, tgt := { num := 132, suffix := 0 }, tgtAyat := 1, tgtHuruf := 4 },
  { src := { num := 133, suffix := 0 }, tgt := { num := 132, suffix := 0 }, tgtAyat := 1, tgtHuruf := 4 },
  { src := { num := 133, suffix := 0 }, tgt := { num := 133, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 135, suffix := 0 }, tgt := { num := 134, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 136, suffix := 0 }, tgt := { num := 121, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 136, suffix := 0 }, tgt := { num := 132, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 136, suffix := 0 }, tgt := { num := 136, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 137, suffix := 0 }, tgt := { num := 450, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 137, suffix := 0 }, tgt := { num := 451, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 137, suffix := 0 }, tgt := { num := 452, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 138, suffix := 0 }, tgt := { num := 138, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 142, suffix := 0 }, tgt := { num := 136, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 142, suffix := 0 }, tgt := { num := 101, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 142, suffix := 0 }, tgt := { num := 136, suffix := 0 }, tgtAyat := 1, tgtHuruf := 5 },
  { src := { num := 188, suffix := 0 }, tgt := { num := 188, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 188, suffix := 0 }, tgt := { num := 188, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 188, suffix := 0 }, tgt := { num := 188, suffix := 0 }, tgtAyat := 3, tgtHuruf := 0 },
  { src := { num := 188, suffix := 0 }, tgt := { num := 188, suffix := 0 }, tgtAyat := 3, tgtHuruf := 0 },
  { src := { num := 190, suffix := 0 }, tgt := { num := 190, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 193, suffix := 0 }, tgt := { num := 193, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 194, suffix := 0 }, tgt := { num := 194, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 195, suffix := 0 }, tgt := { num := 195, suffix := 0 }, tgtAyat := 1, tgtHuruf := 2 },
  { src := { num := 196, suffix := 0 }, tgt := { num := 191, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 196, suffix := 0 }, tgt := { num := 193, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 196, suffix := 0 }, tgt := { num := 194, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 199, suffix := 0 }, tgt := { num := 199, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 203, suffix := 0 }, tgt := { num := 203, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 206, suffix := 0 }, tgt := { num := 205, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 207, suffix := 0 }, tgt := { num := 205, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 208, suffix := 0 }, tgt := { num := 205, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 209, suffix := 0 }, tgt := { num := 197, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 209, suffix := 0 }, tgt := { num := 202, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 209, suffix := 0 }, tgt := { num := 205, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 209, suffix := 0 }, tgt := { num := 206, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 209, suffix := 0 }, tgt := { num := 208, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 209, suffix := 0 }, tgt := { num := 197, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 209, suffix := 0 }, tgt := { num := 202, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 209, suffix := 0 }, tgt := { num := 205, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 209, suffix := 0 }, tgt := { num := 206, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 209, suffix := 0 }, tgt := { num := 208, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 212, suffix := 0 }, tgt := { num := 212, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 212, suffix := 0 }, tgt := { num := 212, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 215, suffix := 0 }, tgt := { num := 210, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 215, suffix := 0 }, tgt := { num := 214, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 216, suffix := 0 }, tgt := { num := 210, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 216, suffix := 0 }, tgt := { num := 212, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 218, suffix := 0 }, tgt := { num := 218, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 220, suffix := 0 }, tgt := { num := 218, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 220, suffix := 0 }, tgt := { num := 219, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 220, suffix := 0 }, tgt := { num := 220, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 223, suffix := 0 }, tgt := { num := 221, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 223, suffix := 0 }, tgt := { num := 222, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 228, suffix := 0 }, tgt := { num := 86, suffix := 0 }, tgtAyat := 0, tgtHuruf := 6 },
  { src := { num := 228, suffix := 0 }, tgt := { num := 228, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 229, suffix := 0 }, tgt := { num := 226, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 229, suffix := 0 }, tgt := { num := 228, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 229, suffix := 0 }, tgt := { num := 229, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 230, suffix := 0 }, tgt := { num := 226, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 230, suffix := 0 }, tgt := { num := 228, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 240, suffix := 0 }, tgt := { num := 240, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 240, suffix := 0 }, tgt := { num := 240, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 240, suffix := 0 }, tgt := { num := 240, suffix := 0 }, tgtAyat := 3, tgtHuruf := 0 },
  { src := { num := 241, suffix := 0 }, tgt := { num := 241, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 241, suffix := 0 }, tgt := { num := 241, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 241, suffix := 0 }, tgt := { num := 241, suffix := 0 }, tgtAyat := 3, tgtHuruf := 0 },
  { src := { num := 243, suffix := 0 }, tgt := { num := 86, suffix := 0 }, tgtAyat := 0, tgtHuruf := 6 },
  { src := { num := 243, suffix := 0 }, tgt := { num := 243, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 248, suffix := 0 }, tgt := { num := 20, suffix := 0 }, tgtAyat := 0, tgtHuruf := 4 },
  { src := { num := 248, suffix := 0 }, tgt := { num := 248, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 248, suffix := 0 }, tgt := { num := 248, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 250, suffix := 0 }, tgt := { num := 86, suffix := 0 }, tgtAyat := 0, tgtHuruf := 6 },
  { src := { num := 250, suffix := 0 }, tgt := { num := 250, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 251, suffix := 0 }, tgt := { num := 86, suffix := 0 }, tgtAyat := 0, tgtHuruf := 6 },
  { src := { num := 251, suffix := 0 }, tgt := { num := 251, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 251, suffix := 0 }, tgt := { num := 251, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 252, suffix := 0 }, tgt := { num := 252, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 253, suffix := 0 }, tgt := { num := 191, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 253, suffix := 0 }, tgt := { num := 194, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 253, suffix := 0 }, tgt := { num := 205, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 253, suffix := 0 }, tgt := { num := 208, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 253, suffix := 0 }, tgt := { num := 212, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 253, suffix := 0 }, tgt := { num := 308, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 253, suffix := 0 }, tgt := { num := 310, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 254, suffix := 0 }, tgt := { num := 191, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 254, suffix := 0 }, tgt := { num := 198, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 254, suffix := 0 }, tgt := { num := 200, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 254, suffix := 0 }, tgt := { num := 202, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 254, suffix := 0 }, tgt := { num := 205, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 254, suffix := 0 }, tgt := { num := 206, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 254, suffix := 0 }, tgt := { num := 208, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 254, suffix := 0 }, tgt := { num := 211, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 254, suffix := 0 }, tgt := { num := 217, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 254, suffix := 0 }, tgt := { num := 254, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 254, suffix := 0 }, tgt := { num := 254, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 255, suffix := 0 }, tgt := { num := 253, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 255, suffix := 0 }, tgt := { num := 254, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 257, suffix := 0 }, tgt := { num := 257, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 257, suffix := 0 }, tgt := { num := 257, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 257, suffix := 0 }, tgt := { num := 257, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 258, suffix := 0 }, tgt := { num := 31, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 258, suffix := 0 }, tgt := { num := 32, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 258, suffix := 0 }, tgt := { num := 258, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 258, suffix := 0 }, tgt := { num := 258, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 260, suffix := 0 }, tgt := { num := 260, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 260, suffix := 0 }, tgt := { num := 260, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 260, suffix := 0 }, tgt := { num := 260, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 261, suffix := 0 }, tgt := { num := 261, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 262, suffix := 0 }, tgt := { num := 66, suffix := 0 }, tgtAyat := 1, tgtHuruf := 4 },
  { src := { num := 262, suffix := 0 }, tgt := { num := 262, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 262, suffix := 0 }, tgt := { num := 262, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 262, suffix := 0 }, tgt := { num := 262, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 262, suffix := 0 }, tgt := { num := 262, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 274, suffix := 0 }, tgt := { num := 274, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 278, suffix := 0 }, tgt := { num := 278, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 278, suffix := 0 }, tgt := { num := 278, suffix := 0 }, tgtAyat := 2, tgtHuruf := 0 },
  { src := { num := 278, suffix := 0 }, tgt := { num := 278, suffix := 0 }, tgtAyat := 2, tgtHuruf := 0 },
  { src := { num := 280, suffix := 0 }, tgt := { num := 280, suffix := 0 }, tgtAyat := 1, tgtHuruf := 2 },
  { src := { num := 280, suffix := 0 }, tgt := { num := 280, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 282, suffix := 0 }, tgt := { num := 282, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 282, suffix := 0 }, tgt := { num := 282, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 289, suffix := 0 }, tgt := { num := 289, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 289, suffix := 0 }, tgt := { num := 289, suffix := 0 }, tgtAyat := 2, tgtHuruf := 0 },
  { src := { num := 291, suffix := 0 }, tgt := { num := 291, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 292, suffix := 0 }, tgt := { num := 292, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 293, suffix := 0 }, tgt := { num := 293, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 293, suffix := 0 }, tgt := { num := 293, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 293, suffix := 0 }, tgt := { num := 293, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 295, suffix := 0 }, tgt := { num := 295, suffix := 0 }, tgtAyat := 1, tgtHuruf := 1 },
  { src := { num := 295, suffix := 0 }, tgt := { num := 295, suffix := 0 }, tgtAyat := 1, tgtHuruf := 1 },
  { src := { num := 300, suffix := 0 }, tgt := { num := 300, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 301, suffix := 0 }, tgt := { num := 300, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 301, suffix := 0 }, tgt := { num := 86, suffix := 0 }, tgtAyat := 0, tgtHuruf := 6 },
  { src := { num := 301, suffix := 0 }, tgt := { num := 301, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 307, suffix := 0 }, tgt := { num := 307, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 308, suffix := 0 }, tgt := { num := 308, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 308, suffix := 0 }, tgt := { num := 308, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 309, suffix := 0 }, tgt := { num := 308, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 323, suffix := 0 }, tgt := { num := 323, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 323, suffix := 0 }, tgt := { num := 323, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 324, suffix := 0 }, tgt := { num := 324, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 324, suffix := 0 }, tgt := { num := 324, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 337, suffix := 0 }, tgt := { num := 337, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 337, suffix := 0 }, tgt := { num := 337, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 340, suffix := 0 }, tgt := { num := 340, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 342, suffix := 0 }, tgt := { num := 342, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 342, suffix := 0 }, tgt := { num := 342, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 343, suffix := 0 }, tgt := { num := 343, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 343, suffix := 0 }, tgt := { num := 343, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 346, suffix := 0 }, tgt := { num := 346, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 349, suffix := 0 }, tgt := { num := 347, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 349, suffix := 0 }, tgt := { num := 348, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 350, suffix := 0 }, tgt := { num := 347, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 358, suffix := 0 }, tgt := { num := 358, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 359, suffix := 0 }, tgt := { num := 359, suffix := 0 }, tgtAyat := 1, tgtHuruf := 2 },
  { src := { num := 364, suffix := 0 }, tgt := { num := 364, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 364, suffix := 0 }, tgt := { num := 364, suffix := 0 }, tgtAyat := 2, tgtHuruf := 0 },
  { src := { num := 367, suffix := 0 }, tgt := { num := 289, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 367, suffix := 0 }, tgt := { num := 364, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 367, suffix := 0 }, tgt := { num := 366, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 368, suffix := 0 }, tgt := { num := 20, suffix := 0 }, tgtAyat := 0, tgtHuruf := 2 },
  { src := { num := 368, suffix := 0 }, tgt := { num := 21, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 369, suffix := 0 }, tgt := { num := 20, suffix := 0 }, tgtAyat := 0, tgtHuruf := 2 },
  { src := { num := 369, suffix := 0 }, tgt := { num := 21, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 372, suffix := 0 }, tgt := { num := 372, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 373, suffix := 0 }, tgt := { num := 86, suffix := 0 }, tgtAyat := 0, tgtHuruf := 1 },
  { src := { num := 373, suffix := 0 }, tgt := { num := 373, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 373, suffix := 0 }, tgt := { num := 373, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 375, suffix := 0 }, tgt := { num := 374, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 375, suffix := 0 }, tgt := { num := 374, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 375, suffix := 0 }, tgt := { num := 374, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 378, suffix := 0 }, tgt := { num := 375, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 378, suffix := 0 }, tgt := { num := 377, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 381, suffix := 0 }, tgt := { num := 374, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 381, suffix := 0 }, tgt := { num := 377, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 381, suffix := 0 }, tgt := { num := 86, suffix := 0 }, tgtAyat := 0, tgtHuruf := 1 },
  { src := { num := 381, suffix := 0 }, tgt := { num := 381, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 384, suffix := 0 }, tgt := { num := 66, suffix := 0 }, tgtAyat := 1, tgtHuruf := 3 },
  { src := { num := 384, suffix := 0 }, tgt := { num := 384, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 385, suffix := 0 }, tgt := { num := 66, suffix := 0 }, tgtAyat := 1, tgtHuruf := 3 },
  { src := { num := 385, suffix := 0 }, tgt := { num := 385, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 386, suffix := 0 }, tgt := { num := 66, suffix := 0 }, tgtAyat := 1, tgtHuruf := 3 },
  { src := { num := 386, suffix := 0 }, tgt := { num := 386, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 387, suffix := 0 }, tgt := { num := 66, suffix := 0 }, tgtAyat := 1, tgtHuruf := 3 },
  { src := { num := 387, suffix := 0 }, tgt := { num := 387, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 388, suffix := 0 }, tgt := { num := 384, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 388, suffix := 0 }, tgt := { num := 385, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 388, suffix := 0 }, tgt := { num := 66, suffix := 0 }, tgtAyat := 1, tgtHuruf := 4 },
  { src := { num := 388, suffix := 0 }, tgt := { num := 388, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 388, suffix := 0 }, tgt := { num := 388, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 389, suffix := 0 }, tgt := { num := 382, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 389, suffix := 0 }, tgt := { num := 384, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 389, suffix := 0 }, tgt := { num := 385, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 389, suffix := 0 }, tgt := { num := 388, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 390, suffix := 0 }, tgt := { num := 382, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 390, suffix := 0 }, tgt := { num := 390, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 392, suffix := 0 }, tgt := { num := 392, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 392, suffix := 0 }, tgt := { num := 392, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 393, suffix := 0 }, tgt := { num := 392, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 393, suffix := 0 }, tgt := { num := 393, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 395, suffix := 0 }, tgt := { num := 395, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 395, suffix := 0 }, tgt := { num := 395, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 398, suffix := 0 }, tgt := { num := 398, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 402, suffix := 0 }, tgt := { num := 402, suffix := 0 }, tgtAyat := 1, tgtHuruf := 1 },
  { src := { num := 405, suffix := 0 }, tgt := { num := 403, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 405, suffix := 0 }, tgt := { num := 86, suffix := 0 }, tgtAyat := 0, tgtHuruf := 4 },
  { src := { num := 407, suffix := 0 }, tgt := { num := 407, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 410, suffix := 0 }, tgt := { num := 408, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 410, suffix := 0 }, tgt := { num := 409, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 410, suffix := 0 }, tgt := { num := 410, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 411, suffix := 0 }, tgt := { num := 25, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 411, suffix := 0 }, tgt := { num := 26, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 411, suffix := 0 }, tgt := { num := 30, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 411, suffix := 0 }, tgt := { num := 411, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 411, suffix := 0 }, tgt := { num := 411, suffix := 0 }, tgtAyat := 2, tgtHuruf := 0 },
  { src := { num := 412, suffix := 0 }, tgt := { num := 25, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 412, suffix := 0 }, tgt := { num := 26, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 412, suffix := 0 }, tgt := { num := 30, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 412, suffix := 0 }, tgt := { num := 412, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 412, suffix := 0 }, tgt := { num := 412, suffix := 0 }, tgtAyat := 2, tgtHuruf := 0 },
  { src := { num := 416, suffix := 0 }, tgt := { num := 414, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 416, suffix := 0 }, tgt := { num := 415, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 416, suffix := 0 }, tgt := { num := 414, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 416, suffix := 0 }, tgt := { num := 415, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 419, suffix := 0 }, tgt := { num := 419, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 421, suffix := 0 }, tgt := { num := 419, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 421, suffix := 0 }, tgt := { num := 420, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 422, suffix := 0 }, tgt := { num := 422, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 423, suffix := 0 }, tgt := { num := 414, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 423, suffix := 0 }, tgt := { num := 422, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 424, suffix := 0 }, tgt := { num := 86, suffix := 0 }, tgtAyat := 0, tgtHuruf := 6 },
  { src := { num := 424, suffix := 0 }, tgt := { num := 424, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 424, suffix := 0 }, tgt := { num := 424, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 425, suffix := 0 }, tgt := { num := 425, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 426, suffix := 0 }, tgt := { num := 86, suffix := 0 }, tgtAyat := 0, tgtHuruf := 6 },
  { src := { num := 426, suffix := 0 }, tgt := { num := 426, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 428, suffix := 0 }, tgt := { num := 428, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 428, suffix := 0 }, tgt := { num := 428, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 429, suffix := 0 }, tgt := { num := 429, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 429, suffix := 0 }, tgt := { num := 429, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 429, suffix := 0 }, tgt := { num := 429, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 430, suffix := 0 }, tgt := { num := 429, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 431, suffix := 0 }, tgt := { num := 428, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 431, suffix := 0 }, tgt := { num := 429, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 431, suffix := 0 }, tgt := { num := 86, suffix := 0 }, tgtAyat := 0, tgtHuruf := 4 },
  { src := { num := 433, suffix := 0 }, tgt := { num := 433, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 433, suffix := 0 }, tgt := { num := 433, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 434, suffix := 0 }, tgt := { num := 433, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 434, suffix := 0 }, tgt := { num := 434, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 434, suffix := 0 }, tgt := { num := 434, suffix := 0 }, tgtAyat := 2, tgtHuruf := 0 },
  { src := { num := 435, suffix := 0 }, tgt := { num := 434, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 437, suffix := 0 }, tgt := { num := 86, suffix := 0 }, tgtAyat := 0, tgtHuruf := 1 },
  { src := { num := 437, suffix := 0 }, tgt := { num := 437, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 439, suffix := 0 }, tgt := { num := 86, suffix := 0 }, tgtAyat := 0, tgtHuruf := 6 },
  { src := { num := 439, suffix := 0 }, tgt := { num := 439, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 439, suffix := 0 }, tgt := { num := 439, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 440, suffix := 0 }, tgt := { num := 433, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 440, suffix := 0 }, tgt := { num := 434, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 440, suffix := 0 }, tgt := { num := 436, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 440, suffix := 0 }, tgt := { num := 438, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 441, suffix := 0 }, tgt := { num := 433, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 441, suffix := 0 }, tgt := { num := 439, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 441, suffix := 0 }, tgt := { num := 433, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 441, suffix := 0 }, tgt := { num := 434, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 441, suffix := 0 }, tgt := { num := 436, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 442, suffix := 0 }, tgt := { num := 434, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 442, suffix := 0 }, tgt := { num := 436, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 442, suffix := 0 }, tgt := { num := 439, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 442, suffix := 0 }, tgt := { num := 86, suffix := 0 }, tgtAyat := 0, tgtHuruf := 1 },
  { src := { num := 443, suffix := 0 }, tgt := { num := 443, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 444, suffix := 0 }, tgt := { num := 444, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 445, suffix := 0 }, tgt := { num := 443, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 445, suffix := 0 }, tgt := { num := 444, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 445, suffix := 0 }, tgt := { num := 86, suffix := 0 }, tgtAyat := 0, tgtHuruf := 1 },
  { src := { num := 446, suffix := 0 }, tgt := { num := 446, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 446, suffix := 0 }, tgt := { num := 446, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 446, suffix := 0 }, tgt := { num := 446, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 447, suffix := 0 }, tgt := { num := 447, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 447, suffix := 0 }, tgt := { num := 447, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 448, suffix := 0 }, tgt := { num := 448, suffix := 0 }, tgtAyat := 1, tgtHuruf := 2 },
  { src := { num := 449, suffix := 0 }, tgt := { num := 449, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 452, suffix := 0 }, tgt := { num := 452, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 453, suffix := 0 }, tgt := { num := 453, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 454, suffix := 0 }, tgt := { num := 454, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 454, suffix := 0 }, tgt := { num := 454, suffix := 0 }, tgtAyat := 2, tgtHuruf := 0 },
  { src := { num := 455, suffix := 0 }, tgt := { num := 455, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 456, suffix := 0 }, tgt := { num := 446, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 456, suffix := 0 }, tgt := { num := 450, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 456, suffix := 0 }, tgt := { num := 455, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 456, suffix := 0 }, tgt := { num := 86, suffix := 0 }, tgtAyat := 0, tgtHuruf := 1 },
  { src := { num := 458, suffix := 0 }, tgt := { num := 458, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 460, suffix := 0 }, tgt := { num := 458, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 460, suffix := 0 }, tgt := { num := 459, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 460, suffix := 0 }, tgt := { num := 460, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 463, suffix := 0 }, tgt := { num := 463, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 464, suffix := 0 }, tgt := { num := 464, suffix := 0 }, tgtAyat := 1, tgtHuruf := 1 },
  { src := { num := 464, suffix := 0 }, tgt := { num := 464, suffix := 0 }, tgtAyat := 1, tgtHuruf := 2 },
  { src := { num := 465, suffix := 0 }, tgt := { num := 464, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 465, suffix := 0 }, tgt := { num := 86, suffix := 0 }, tgtAyat := 0, tgtHuruf := 1 },
  { src := { num := 465, suffix := 0 }, tgt := { num := 463, suffix := 0 }, tgtAyat := 2, tgtHuruf := 0 },
  { src := { num := 465, suffix := 0 }, tgt := { num := 465, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 466, suffix := 0 }, tgt := { num := 466, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 466, suffix := 0 }, tgt := { num := 466, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 466, suffix := 0 }, tgt := { num := 466, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 466, suffix := 0 }, tgt := { num := 466, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 467, suffix := 0 }, tgt := { num := 467, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 467, suffix := 0 }, tgt := { num := 467, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 468, suffix := 0 }, tgt := { num := 468, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 469, suffix := 0 }, tgt := { num := 469, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 470, suffix := 0 }, tgt := { num := 466, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 470, suffix := 0 }, tgt := { num := 469, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 471, suffix := 0 }, tgt := { num := 467, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 471, suffix := 0 }, tgt := { num := 470, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 471, suffix := 0 }, tgt := { num := 471, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 471, suffix := 0 }, tgt := { num := 471, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 473, suffix := 0 }, tgt := { num := 473, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 473, suffix := 0 }, tgt := { num := 473, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 473, suffix := 0 }, tgt := { num := 473, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 473, suffix := 0 }, tgt := { num := 473, suffix := 0 }, tgtAyat := 4, tgtHuruf := 0 },
  { src := { num := 473, suffix := 0 }, tgt := { num := 473, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 473, suffix := 0 }, tgt := { num := 473, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 473, suffix := 0 }, tgt := { num := 473, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 473, suffix := 0 }, tgt := { num := 473, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 473, suffix := 0 }, tgt := { num := 473, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 473, suffix := 0 }, tgt := { num := 473, suffix := 0 }, tgtAyat := 4, tgtHuruf := 0 },
  { src := { num := 473, suffix := 0 }, tgt := { num := 473, suffix := 0 }, tgtAyat := 4, tgtHuruf := 0 },
  { src := { num := 473, suffix := 0 }, tgt := { num := 473, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 473, suffix := 0 }, tgt := { num := 473, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 475, suffix := 0 }, tgt := { num := 474, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 475, suffix := 0 }, tgt := { num := 66, suffix := 0 }, tgtAyat := 1, tgtHuruf := 3 },
  { src := { num := 475, suffix := 0 }, tgt := { num := 86, suffix := 0 }, tgtAyat := 0, tgtHuruf := 6 },
  { src := { num := 475, suffix := 0 }, tgt := { num := 475, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 477, suffix := 0 }, tgt := { num := 477, suffix := 0 }, tgtAyat := 1, tgtHuruf := 5 },
  { src := { num := 477, suffix := 0 }, tgt := { num := 477, suffix := 0 }, tgtAyat := 1, tgtHuruf := 6 },
  { src := { num := 478, suffix := 0 }, tgt := { num := 476, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 478, suffix := 0 }, tgt := { num := 477, suffix := 0 }, tgtAyat := 1, tgtHuruf := 6 },
  { src := { num := 479, suffix := 0 }, tgt := { num := 479, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 479, suffix := 0 }, tgt := { num := 479, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 479, suffix := 0 }, tgt := { num := 479, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 479, suffix := 0 }, tgt := { num := 479, suffix := 0 }, tgtAyat := 2, tgtHuruf := 1 },
  { src := { num := 480, suffix := 0 }, tgt := { num := 476, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 480, suffix := 0 }, tgt := { num := 479, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 480, suffix := 0 }, tgt := { num := 86, suffix := 0 }, tgtAyat := 0, tgtHuruf := 1 },
  { src := { num := 481, suffix := 0 }, tgt := { num := 476, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 481, suffix := 0 }, tgt := { num := 479, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 481, suffix := 0 }, tgt := { num := 481, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 482, suffix := 0 }, tgt := { num := 479, suffix := 0 }, tgtAyat := 2, tgtHuruf := 0 },
  { src := { num := 482, suffix := 0 }, tgt := { num := 482, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 483, suffix := 0 }, tgt := { num := 483, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 484, suffix := 0 }, tgt := { num := 481, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 484, suffix := 0 }, tgt := { num := 482, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 484, suffix := 0 }, tgt := { num := 483, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 485, suffix := 0 }, tgt := { num := 482, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 485, suffix := 0 }, tgt := { num := 483, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 485, suffix := 0 }, tgt := { num := 86, suffix := 0 }, tgtAyat := 0, tgtHuruf := 1 },
  { src := { num := 487, suffix := 0 }, tgt := { num := 486, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 488, suffix := 0 }, tgt := { num := 486, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 489, suffix := 0 }, tgt := { num := 486, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 490, suffix := 0 }, tgt := { num := 481, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 490, suffix := 0 }, tgt := { num := 486, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 490, suffix := 0 }, tgt := { num := 489, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 491, suffix := 0 }, tgt := { num := 486, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 491, suffix := 0 }, tgt := { num := 488, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 491, suffix := 0 }, tgt := { num := 489, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 491, suffix := 0 }, tgt := { num := 66, suffix := 0 }, tgtAyat := 1, tgtHuruf := 3 },
  { src := { num := 491, suffix := 0 }, tgt := { num := 86, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 491, suffix := 0 }, tgt := { num := 86, suffix := 0 }, tgtAyat := 0, tgtHuruf := 6 },
  { src := { num := 491, suffix := 0 }, tgt := { num := 491, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 494, suffix := 0 }, tgt := { num := 492, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 494, suffix := 0 }, tgt := { num := 493, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 503, suffix := 0 }, tgt := { num := 503, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 503, suffix := 0 }, tgt := { num := 503, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 510, suffix := 0 }, tgt := { num := 481, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 510, suffix := 0 }, tgt := { num := 492, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 510, suffix := 0 }, tgt := { num := 509, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 510, suffix := 0 }, tgt := { num := 509, suffix := 0 }, tgtAyat := 0, tgtHuruf := 2 },
  { src := { num := 512, suffix := 0 }, tgt := { num := 511, suffix := 0 }, tgtAyat := 0, tgtHuruf := 3 },
  { src := { num := 513, suffix := 0 }, tgt := { num := 511, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 513, suffix := 0 }, tgt := { num := 512, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 517, suffix := 0 }, tgt := { num := 512, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 518, suffix := 0 }, tgt := { num := 516, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 520, suffix := 0 }, tgt := { num := 481, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 520, suffix := 0 }, tgt := { num := 520, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 521, suffix := 0 }, tgt := { num := 521, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 526, suffix := 0 }, tgt := { num := 481, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 526, suffix := 0 }, tgt := { num := 521, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 526, suffix := 0 }, tgt := { num := 525, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 528, suffix := 0 }, tgt := { num := 528, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 531, suffix := 0 }, tgt := { num := 531, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 532, suffix := 0 }, tgt := { num := 532, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 538, suffix := 0 }, tgt := { num := 537, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 539, suffix := 0 }, tgt := { num := 539, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 543, suffix := 0 }, tgt := { num := 543, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 544, suffix := 0 }, tgt := { num := 542, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 544, suffix := 0 }, tgt := { num := 543, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 545, suffix := 0 }, tgt := { num := 542, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 545, suffix := 0 }, tgt := { num := 543, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 545, suffix := 0 }, tgt := { num := 542, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 545, suffix := 0 }, tgt := { num := 543, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 546, suffix := 0 }, tgt := { num := 542, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 546, suffix := 0 }, tgt := { num := 543, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 546, suffix := 0 }, tgt := { num := 546, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 553, suffix := 0 }, tgt := { num := 553, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 554, suffix := 0 }, tgt := { num := 553, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 554, suffix := 0 }, tgt := { num := 554, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 556, suffix := 0 }, tgt := { num := 556, suffix := 0 }, tgtAyat := 1, tgtHuruf := 3 },
  { src := { num := 557, suffix := 0 }, tgt := { num := 547, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 557, suffix := 0 }, tgt := { num := 553, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 557, suffix := 0 }, tgt := { num := 556, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 559, suffix := 0 }, tgt := { num := 542, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 559, suffix := 0 }, tgt := { num := 543, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 560, suffix := 0 }, tgt := { num := 542, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 560, suffix := 0 }, tgt := { num := 543, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 562, suffix := 0 }, tgt := { num := 562, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 569, suffix := 0 }, tgt := { num := 569, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 574, suffix := 0 }, tgt := { num := 574, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 575, suffix := 0 }, tgt := { num := 575, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 575, suffix := 0 }, tgt := { num := 575, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 576, suffix := 0 }, tgt := { num := 576, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 576, suffix := 0 }, tgt := { num := 576, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 577, suffix := 0 }, tgt := { num := 577, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 577, suffix := 0 }, tgt := { num := 577, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 577, suffix := 0 }, tgt := { num := 577, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 578, suffix := 0 }, tgt := { num := 578, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 578, suffix := 0 }, tgt := { num := 578, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 578, suffix := 0 }, tgt := { num := 578, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 579, suffix := 0 }, tgt := { num := 579, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 580, suffix := 0 }, tgt := { num := 579, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 580, suffix := 0 }, tgt := { num := 580, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 584, suffix := 0 }, tgt := { num := 584, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 584, suffix := 0 }, tgt := { num := 584, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 588, suffix := 0 }, tgt := { num := 586, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 588, suffix := 0 }, tgt := { num := 587, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 588, suffix := 0 }, tgt := { num := 588, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 589, suffix := 0 }, tgt := { num := 589, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 589, suffix := 0 }, tgt := { num := 589, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 590, suffix := 0 }, tgt := { num := 590, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 590, suffix := 0 }, tgt := { num := 590, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 592, suffix := 0 }, tgt := { num := 86, suffix := 0 }, tgtAyat := 0, tgtHuruf := 1 },
  { src := { num := 592, suffix := 0 }, tgt := { num := 592, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 593, suffix := 0 }, tgt := { num := 591, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 596, suffix := 0 }, tgt := { num := 594, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 596, suffix := 0 }, tgt := { num := 595, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 597, suffix := 0 }, tgt := { num := 66, suffix := 0 }, tgtAyat := 1, tgtHuruf := 6 },
  { src := { num := 597, suffix := 0 }, tgt := { num := 120, suffix := 0 }, tgtAyat := 1, tgtHuruf := 4 },
  { src := { num := 597, suffix := 0 }, tgt := { num := 597, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 606, suffix := 0 }, tgt := { num := 606, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 607, suffix := 0 }, tgt := { num := 607, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 607, suffix := 0 }, tgt := { num := 607, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 609, suffix := 0 }, tgt := { num := 609, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 610, suffix := 0 }, tgt := { num := 610, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 613, suffix := 0 }, tgt := { num := 613, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 306, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 307, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 603, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 604, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 605, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 606, suffix := 0 }, tgtAyat := 2, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 606, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 598, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 599, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 473, suffix := 0 }, tgtAyat := 4, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 415, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 417, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 600, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 601, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 407, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 441, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 243, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 332, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 258, suffix := 0 }, tgtAyat := 2, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 244, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 245, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 234, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 235, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 236, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 237, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 238, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 239, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 609, suffix := 0 }, tgtAyat := 1, tgtHuruf := 1 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 609, suffix := 0 }, tgtAyat := 2, tgtHuruf := 1 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 610, suffix := 0 }, tgtAyat := 1, tgtHuruf := 1 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 610, suffix := 0 }, tgtAyat := 2, tgtHuruf := 1 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 609, suffix := 0 }, tgtAyat := 1, tgtHuruf := 2 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 609, suffix := 0 }, tgtAyat := 2, tgtHuruf := 2 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 610, suffix := 0 }, tgtAyat := 1, tgtHuruf := 2 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 610, suffix := 0 }, tgtAyat := 2, tgtHuruf := 2 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 609, suffix := 0 }, tgtAyat := 1, tgtHuruf := 3 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 609, suffix := 0 }, tgtAyat := 2, tgtHuruf := 3 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 610, suffix := 0 }, tgtAyat := 1, tgtHuruf := 3 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 610, suffix := 0 }, tgtAyat := 2, tgtHuruf := 3 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 607, suffix := 0 }, tgtAyat := 2, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 607, suffix := 0 }, tgtAyat := 1, tgtHuruf := 1 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 607, suffix := 0 }, tgtAyat := 1, tgtHuruf := 2 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 607, suffix := 0 }, tgtAyat := 1, tgtHuruf := 3 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 608, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 457, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 398, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 374, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 375, suffix := 0 }, tgtAyat := 1, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 375, suffix := 0 }, tgtAyat := 2, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 375, suffix := 0 }, tgtAyat := 3, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 295, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 296, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 297, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 299, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 622, suffix := 0 }, tgtAyat := 1, tgtHuruf := 3 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 622, suffix := 0 }, tgtAyat := 1, tgtHuruf := 8 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 622, suffix := 0 }, tgtAyat := 1, tgtHuruf := 12 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 622, suffix := 0 }, tgtAyat := 1, tgtHuruf := 13 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 622, suffix := 0 }, tgtAyat := 1, tgtHuruf := 14 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 622, suffix := 0 }, tgtAyat := 1, tgtHuruf := 15 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 622, suffix := 0 }, tgtAyat := 1, tgtHuruf := 16 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 622, suffix := 0 }, tgtAyat := 1, tgtHuruf := 17 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 622, suffix := 0 }, tgtAyat := 1, tgtHuruf := 18 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 622, suffix := 0 }, tgtAyat := 1, tgtHuruf := 19 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 622, suffix := 0 }, tgtAyat := 1, tgtHuruf := 20 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 622, suffix := 0 }, tgtAyat := 1, tgtHuruf := 21 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 622, suffix := 0 }, tgtAyat := 1, tgtHuruf := 23 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 622, suffix := 0 }, tgtAyat := 1, tgtHuruf := 24 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 622, suffix := 0 }, tgtAyat := 1, tgtHuruf := 25 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 622, suffix := 0 }, tgtAyat := 1, tgtHuruf := 26 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 622, suffix := 0 }, tgtAyat := 1, tgtHuruf := 27 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 622, suffix := 0 }, tgtAyat := 1, tgtHuruf := 54 },
  { src := { num := 622, suffix := 0 }, tgt := { num := 622, suffix := 0 }, tgtAyat := 1, tgtHuruf := 81 }
]

def mkStruckKeysAug2026 : List PasalKey := [{ num := 240, suffix := 0 }, { num := 241, suffix := 0 }]
def mkPartialKeysAug2026 : List PasalKey := [{ num := 237, suffix := 0 }]
def mkConditionalKeysAug2026 : List PasalKey := [{ num := 220, suffix := 0 }]

-- =============================================================================
-- 5 Kernel-Computed L1 Structural Theorems (Strictly Zero Axioms!)
-- =============================================================================

/-- Theorem L1-1 (Enacted UU 1/2023 Article Count & Appendix Baseline):
    Verifies all 624 keys resolve in `lookup2023` and carry 0 dangling Lampiran self-references. -/
theorem enacted_2023_counts :
    allKeys2023.length = 624 ∧
    (allKeys2023.all (fun k => (lookup2023 k).isSome)) = true ∧
    collectLampiranFaults 0 lookup2023 allKeys2023 = [] := by
  decide

/-- Theorem L1-2 (Full-Graph Scan of Enacted UU 1/2023 Cross-References):
    Validating ALL 661 internal edges against ALL 624 provisions inside Lean's kernel
    discovers EXACTLY 3 dangling references — all inside Pasal 622(18) pointing to nonexistent
    Pasal 375 huruf b (code 2), huruf a (code 1), and huruf b (code 2). -/
theorem enacted_2023_pasal622_18_dangling_hurufs :
    findDanglingEdges lookup2023 edges2023 = [
      { src := { num := 622, suffix := 0 }, tgt := { num := 375, suffix := 0 }, tgtAyat := 0, tgtHuruf := 2 },
      { src := { num := 622, suffix := 0 }, tgt := { num := 375, suffix := 0 }, tgtAyat := 0, tgtHuruf := 1 },
      { src := { num := 622, suffix := 0 }, tgt := { num := 375, suffix := 0 }, tgtAyat := 0, tgtHuruf := 2 }
    ] := by
  decide

/-- Theorem L1-3 (UU 1/2026 Patch Algebra & Full-Graph Repair):
    Applying all 51 structural ops of UU 1/2026 Pasal VII (48 amend + insert 599A - delete 615/616)
    inside Lean's kernel produces 623 living provisions AND resolves ALL 669 post-2026
    internal cross-references with 0 dangling edges. -/
theorem bill_linter_uu_1_2026_fixes_pasal622_18 :
    (applyPatchKeys allKeys2023 patchKeyOpsUU1_2026).length = 623 ∧
    ((applyPatchKeys allKeys2023 patchKeyOpsUU1_2026).all (fun k => (lookupPost2026 k).isSome)) = true ∧
    (lookupPost2026 { num := 615, suffix := 0 }).isNone = true ∧
    (lookupPost2026 { num := 616, suffix := 0 }).isNone = true ∧
    findDanglingEdges lookupPost2026 edgesPost2026 = [] := by
  decide

/-- Theorem L1-4 (UU 1/2026 Bill-Linter Regression Discovery):
    Scanning all 623 post-patch provisions inside Lean's kernel discovers that UU 1/2026 Angka 10
    introduces exactly 1 dangling cross-statute appendix self-reference: Pasal 82 -> Lampiran III
    (while UU 1/2023 itself has 0 Lampiran). -/
theorem bill_linter_uu_1_2026_introduces_pasal82_lampiran_fault :
    collectLampiranFaults 0 lookup2023 allKeys2023 = [] ∧
    collectLampiranFaults 0 lookupPost2026 (applyPatchKeys allKeys2023 patchKeyOpsUU1_2026) = [(82, 3)] := by
  decide

/-- Theorem L1-5 (Living-Law Constitutional Court Overlay Over Full Post-2026 Edge Graph):
    Filtering ALL 669 post-2026 internal edges against the August 2026 MK PUU
    invalidations (Pasal 240, 241 struck; Pasal 237 huruf c struck) proves that exactly 1 internal
    KUHP pointer (Pasal 622 -> Pasal 237) now targets a partially invalidated provision. -/
theorem living_law_mk_aug_2026_overlay :
    mkStruckKeysAug2026 = [{ num := 240, suffix := 0 }, { num := 241, suffix := 0 }] ∧
    mkPartialKeysAug2026 = [{ num := 237, suffix := 0 }] ∧
    mkConditionalKeysAug2026 = [{ num := 220, suffix := 0 }] ∧
    findMkAffectedEdges edgesPost2026 (mkStruckKeysAug2026 ++ mkPartialKeysAug2026) = [
      { src := { num := 622, suffix := 0 }, tgt := { num := 237, suffix := 0 }, tgtAyat := 0, tgtHuruf := 0 }
    ] := by
  decide

#print axioms enacted_2023_counts
#print axioms enacted_2023_pasal622_18_dangling_hurufs
#print axioms bill_linter_uu_1_2026_fixes_pasal622_18
#print axioms bill_linter_uu_1_2026_introduces_pasal82_lampiran_fault
#print axioms living_law_mk_aug_2026_overlay

end PasalKUHP.L1
