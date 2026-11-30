import BuchstabSwitchingK2.FiniteSlabs.SwitchedAnalyticBridge
import BuchstabSwitchingK2.FiniteSlabs.SwAuditData

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Shared Folded Head-Seed Soundness Interface (`SwHeadInterface.lean`)

Locks the exact `SwHeadSeedValid` contract shared between:
- `SwHeadSound` (proves `SwHeadSeedValid` for all 4 folded-head configs `(16,47,T)`, `(8,47,T)`,
  `(8,47,F)`, `(8,19,F)` across `sn ∈ 0..4`), and
- `SwMomSound` (consumes `SwHeadSeedValid` to prove soundness of `runSwMomLoop`).
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs

/-- Exact ascending `(prime, cost)` head block for each folded-head `(stepInv, foldPrime)` pair. -/
def headBlockFor (si fp : ℕ) : List (ℕ × ℕ) :=
  if si == 16 && fp == 47 then
    [(3,18),(5,26),(7,32),(11,39),(13,42),(17,46),(19,48),(23,51),(29,54),(31,55),(37,58),(41,60),(43,61),(47,62)]
  else if si == 8 && fp == 47 then
    [(3,9),(5,13),(7,16),(11,20),(13,21),(17,23),(19,24),(23,26),(29,27),(31,28),(37,29),(41,30),(43,31),(47,31)]
  else if si == 8 && fp == 19 then
    [(3,9),(5,13),(7,16),(11,20),(13,21),(17,23),(19,24)]
  else []

/-- Exact bin count covered by `headBlockFor si fp`. -/
def headBinsFor (si fp : ℕ) : ℕ :=
  if si == 16 && fp == 47 then 62
  else if si == 8 && fp == 47 then 31
  else if si == 8 && fp == 19 then 24
  else 0

/-- Cost lookup for a prime inside a head block. -/
def headCostOf (blk : List (ℕ × ℕ)) (p : ℕ) : ℕ :=
  (blk.lookup p).getD 0

/-- Weighted-degree sum `∑_{p ∈ U} cost(p)` for a subset `U` of head primes. -/
def headDegOf (blk : List (ℕ × ℕ)) (U : Finset ℕ) : ℝ :=
  ∑ p ∈ U, (headCostOf blk p : ℝ)

/-- Exact Rosser head-block signed divisor coefficient `w(D_h) / φ(∏ D_h)` on `headPrimes := (headBlockFor si fp).reverse`. -/
noncomputable def headRosserCoeff (si fp : ℕ) (side : Bool) (k : ℕ) (D_h : Finset ℕ) : ℝ :=
  rosserSubsetWeight side k (headBlockFor si fp).reverse D_h / (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)

/-- Clamped lookup matching `run_mom30` / `SwAuditData`: returns `rows[k]` when `k < rows.length`,
    otherwise the last entry of `rows`. -/
def headRowAt (rows : List (SwSci18 × SwSci18)) (k : ℕ) : SwSci18 × SwSci18 :=
  rows.getD k (rows.getLastD (SwSci18.one, SwSci18.zero))

/-- **Soundness Contract for a Folded Head Seed (`SwHeadSeedValid`)**:
    Certifies that for every capacity `k ≤ capMax`:
    - `headRowAt sd.rows0 k` upper-bounds the upper-sieve (`side = false`) full conductor sum
      and degree-weighted full conductor sum on `E_h := (headBlockFor si fp).map Prod.fst |>.toFinset`
      at `σ = sn / 4`,
    - `headRowAt sd.rows1 k` upper-bounds the lower-sieve (`side = true`) full conductor sum
      and degree-weighted full conductor sum on `E_h` at `σ = sn / 4`,
    - and for every `cap ≤ capMax`, `(getSwHeadSeed si fp prim sn cap).princLo / SW18` lower-bounds
      `|upperConductorCoeff (headRosserCoeff si fp false cap) E_h ∅|`. -/
structure SwHeadSeedValid (si fp : ℕ) (prim : Bool) (sn capMax : ℕ)
    (rows0 rows1 : List (SwSci18 × SwSci18)) (princLoOf : ℕ → ℤ) : Prop where
  rows0_ne : rows0 ≠ []
  rows1_ne : rows1 ≠ []
  upper_mass_ge : ∀ k ≤ capMax,
    let E_h := ((headBlockFor si fp).map Prod.fst).toFinset
    SwSci18.MemUpper
      (fullConductorSum (upperConductorCoeff (headRosserCoeff si fp false k) E_h)
        (effInterpWeight prim ((sn : ℝ) / 4)) E_h)
      (headRowAt rows0 k).1
  upper_deg_ge : ∀ k ≤ capMax,
    let blk := headBlockFor si fp
    let E_h := (blk.map Prod.fst).toFinset
    SwSci18.MemUpper
      (fullConductorSum (upperConductorCoeff (headRosserCoeff si fp false k) E_h)
        (fun U => effInterpWeight prim ((sn : ℝ) / 4) U * headDegOf blk U) E_h)
      (headRowAt rows0 k).2
  lower_mass_ge : ∀ k ≤ capMax,
    let E_h := ((headBlockFor si fp).map Prod.fst).toFinset
    SwSci18.MemUpper
      (fullConductorSum (upperConductorCoeff (headRosserCoeff si fp true k) E_h)
        (effInterpWeight prim ((sn : ℝ) / 4)) E_h)
      (headRowAt rows1 k).1
  lower_deg_ge : ∀ k ≤ capMax,
    let blk := headBlockFor si fp
    let E_h := (blk.map Prod.fst).toFinset
    SwSci18.MemUpper
      (fullConductorSum (upperConductorCoeff (headRosserCoeff si fp true k) E_h)
        (fun U => effInterpWeight prim ((sn : ℝ) / 4) U * headDegOf blk U) E_h)
      (headRowAt rows1 k).2
  princLo_nn : ∀ k ≤ capMax, 0 ≤ princLoOf k
  princLo_le : ∀ k ≤ capMax,
    let E_h := ((headBlockFor si fp).map Prod.fst).toFinset
    (princLoOf k : ℝ) / (SW18 : ℝ) ≤
      |upperConductorCoeff (headRosserCoeff si fp false k) E_h ∅|

/-- Helper proving `rosserSubsetWeight` is invariant under swapping two adjacent primes of equal cost. -/
theorem rosserSubsetWeight_swap_same_cost (side : Bool) (cap : ℕ)
    {p₁ p₂ c : ℕ} (hne : p₁ ≠ p₂) (rest : List (ℕ × ℕ)) (D : Finset ℕ) :
    rosserSubsetWeight side cap ((p₁, c) :: (p₂, c) :: rest) D =
      rosserSubsetWeight side cap ((p₂, c) :: (p₁, c) :: rest) D := by
  have h12 : p₂ ∈ D.erase p₁ ↔ p₂ ∈ D := by simp [hne.symm]
  have h21 : p₁ ∈ D.erase p₂ ↔ p₁ ∈ D := by simp [hne]
  have herase : (D.erase p₁).erase p₂ = (D.erase p₂).erase p₁ := Finset.erase_right_comm
  cases side with
  | false =>
    simp only [rosserSubsetWeight, h12, h21, herase]
    by_cases hp1 : p₁ ∈ D <;> by_cases hp2 : p₂ ∈ D <;> simp only [hp1, hp2, ↓reduceIte]
  | true =>
    simp only [rosserSubsetWeight, h12, h21, herase]
    by_cases hp1 : p₁ ∈ D <;> by_cases hp2 : p₂ ∈ D <;> simp only [hp1, hp2, ↓reduceIte]

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
