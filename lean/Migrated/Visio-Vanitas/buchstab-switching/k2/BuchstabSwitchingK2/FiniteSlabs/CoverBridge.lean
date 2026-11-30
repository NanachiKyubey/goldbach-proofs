import BuchstabSwitchingK2.FiniteSlabs.CertTypes
import BuchstabSwitchingK2.FiniteSlabs.GridInterval
import BuchstabSwitchingK2.FiniteSlabs.CoverAll
import BuchstabSwitchingK2.FiniteSlabs.SharedDataExt
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk17
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk18
import Mathlib.NumberTheory.ArithmeticFunction.Misc

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Finite Slab Cover Bridge on `[4 * 10^18, 10^1600]` (`CoverBridge.lean`)

Provides the complete integer-to-log endpoint bridge and covering-to-soundness reduction
spanning `[4 * 10^18, 10^1600]` (`[4283 / 100, 3685]`):

1. **Integer-to-Log Endpoint Bridges**:
   - `ten_pow_1600_lt_exp_3685 : (10 : ℝ) ^ 1600 < Real.exp 3685`
   - `log_ge_42p83_rat_of_ge_4e18 : 4 * 10 ^ 18 ≤ N → ((4283 / 100 : ℚ) : ℝ) ≤ Real.log (N : ℝ)`
   - `log_le_3685_of_le_1e1600 : N ≤ 10 ^ 1600 → Real.log (N : ℝ) ≤ (3685 : ℝ)`
   - `log_le_922_of_le_1e400_uncond : N ≤ 10 ^ 400 → Real.log (N : ℝ) ≤ (922 : ℝ)`
   (plus `CoverBridge.*` aliases matching the exact canonical signatures).
2. **Unified `[4283 / 100, 3685]` Zero-Axiom Certificate Cover**:
   - Lifts `CoverAll.coverFrom01` (`[4283/100, 922]` on `sharedGrids`) monotonically to
     `sharedGridsExt` via `BinTab.extends_sound` + `sharedGrid1_bins_extends_ext`.
   - Glues `allChunks` (`Chunk01..Chunk16`) with `extChunks := [chunk17, chunk18]` (`[922, 3685]`)
     via `checkChunkCover_append` to prove `cover_42p83_to_3685_valid`.
3. **General Cover-to-Soundness Bridge**:
   - `exists_valid_cell_of_checkChunkCover`: any real `x ∈ [left, right]` lies in some certified
     cell `c` of a verified `checkChunkCover` with `checkCellCert ... c = true` and `0 < c.netMarginLo`.
   - `finite_cover_sound_of_cell_sound`: lifts any single-cell Chen `1 + 2` soundness theorem
     to every even `N` with `left ≤ Real.log N ≤ right`.
   - `finite_slab_4e18_to_1e1600_of_cell_sound`: instantiates the bridge on `[4 * 10^18, 10^1600]`.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open scoped ArithmeticFunction.Omega

/-! ## Part 1: Exact Integer-to-Log Endpoint Bridges (`4 * 10^18`, `10^400`, `10^1600`) -/

/-- Upper endpoint bridge for East Track (`X_tail = 10 ^ 1600`): `(10 : ℝ) ^ 1600 < Real.exp 3685`. -/
theorem ten_pow_1600_lt_exp_3685 : (10 : ℝ) ^ 1600 < Real.exp 3685 := by
  have hbase : (10005 : ℝ) / 1000 ≤ Real.exp (737 / 320 : ℝ) := by
    have h1 := exp_lower_of_dyadic (x := (737 / 320 : ℝ)) (b := (10005 / 1000 : ℝ))
      1 14 (by decide) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
    simpa only [pow_one] using h1
  have hlt : (10 : ℝ) < Real.exp (737 / 320 : ℝ) := lt_of_lt_of_le (by norm_num) hbase
  have hlog : Real.log 10 < 737 / 320 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hlt
  have hmul : ((1600 : ℕ) : ℝ) * Real.log 10 < 3685 := by
    have hc : ((1600 : ℕ) : ℝ) = 1600 := by norm_num
    rw [hc]
    linarith
  have h10 : (10 : ℝ) ^ (1600 : ℕ) = Real.exp (((1600 : ℕ) : ℝ) * Real.log 10) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 10)]
  change (10 : ℝ) ^ (1600 : ℕ) < Real.exp 3685
  rw [h10]
  exact Real.exp_lt_exp.mpr hmul

/-- Integer-to-log lower bridge (`ℚ → ℝ` cast phrasing):
`4 * 10 ^ 18 ≤ N → ((4283 / 100 : ℚ) : ℝ) ≤ Real.log (N : ℝ)`. -/
theorem log_ge_42p83_rat_of_ge_4e18 {N : ℕ} (hN : 4 * 10 ^ 18 ≤ N) :
    ((4283 / 100 : ℚ) : ℝ) ≤ Real.log (N : ℝ) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat] using log_ge_42p83_of_ge_4e18 hN

/-- Integer-to-log upper bridge for `X_tail = 10 ^ 1600` (unconditional in `N`):
`N ≤ 10 ^ 1600 → Real.log (N : ℝ) ≤ (3685 : ℝ)`. -/
theorem log_le_3685_of_le_1e1600 {N : ℕ} (hN : N ≤ 10 ^ 1600) :
    Real.log (N : ℝ) ≤ (3685 : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · simp only [Nat.cast_zero, Real.log_zero]
    norm_num
  · have hposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hpos
    have hNR : (N : ℝ) ≤ (10 : ℝ) ^ 1600 := by exact_mod_cast hN
    rw [Real.log_le_iff_le_exp hposR]
    exact hNR.trans ten_pow_1600_lt_exp_3685.le

/-- Integer-to-log upper bridge for `10 ^ 400` (unconditional in `N`):
`N ≤ 10 ^ 400 → Real.log (N : ℝ) ≤ (922 : ℝ)`. -/
theorem log_le_922_of_le_1e400_uncond {N : ℕ} (hN : N ≤ 10 ^ 400) :
    Real.log (N : ℝ) ≤ (922 : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · simp only [Nat.cast_zero, Real.log_zero]
    norm_num
  · exact log_le_922_of_le_1e400 hpos hN

namespace CoverBridge

theorem log_ge_42p83_of_ge_4e18 {N : ℕ} (hN : 4 * 10 ^ 18 ≤ N) :
    ((4283 / 100 : ℚ) : ℝ) ≤ Real.log (N : ℝ) :=
  log_ge_42p83_rat_of_ge_4e18 hN

theorem log_le_3685_of_le_1e1600 {N : ℕ} (hN : N ≤ 10 ^ 1600) :
    Real.log (N : ℝ) ≤ (3685 : ℝ) :=
  BuchstabSwitchingK2.FiniteSlabs.log_le_3685_of_le_1e1600 hN

theorem log_le_922_of_le_1e400 {N : ℕ} (hN : N ≤ 10 ^ 400) :
    Real.log (N : ℝ) ≤ (922 : ℝ) :=
  log_le_922_of_le_1e400_uncond hN

end CoverBridge

/-! ## Part 2: Monotonicity Under `BinTab` Extension & Unified `[4283/100, 3685]` Cover -/

/-- Relation expressing that `grids₂` agrees with `grids₁` on all global constants and
extends every prime-bin lookup table `bins.get k = some v`. -/
structure SharedGridsExtends (grids₁ grids₂ : SharedPrimeGrids) : Prop where
  betaMoments_eq : grids₁.betaMomentsSci = grids₂.betaMomentsSci
  linearMoments_eq : grids₁.linearMomentsSci = grids₂.linearMomentsSci
  expThreeHalfDelta_eq : grids₁.expThreeHalfDelta = grids₂.expThreeHalfDelta
  treeMetaTab_eq : grids₁.treeMetaTab = grids₂.treeMetaTab
  grid_ext : ∀ si g₁, findPrimeGrid grids₁ si = some g₁ →
    ∃ g₂, findPrimeGrid grids₂ si = some g₂ ∧
      g₁.betaZeroTab = g₂.betaZeroTab ∧
      ∀ k v, g₁.bins.get k = some v → g₂.bins.get k = some v

private theorem evalOrdinaryBin_of_ext {grids₁ grids₂ : SharedPrimeGrids}
    (hMeta : grids₁.treeMetaTab = grids₂.treeMetaTab)
    {g₁ g₂ : SharedPrimeGrid} (hZ : g₁.betaZeroTab = g₂.betaZeroTab)
    (c : FiniteCellCert) (degSlopeSci logSlopeSci : SciHi) (box : PrimeBinData)
    (j pPower : Nat) (row : OrdDpRow) :
    evalOrdinaryBin grids₁ g₁ c degSlopeSci logSlopeSci box j pPower row =
    evalOrdinaryBin grids₂ g₂ c degSlopeSci logSlopeSci box j pPower row := by
  unfold evalOrdinaryBin ordCoeffAt
  rw [hMeta, hZ]

private theorem evalRunLoop_of_ext {grids₁ grids₂ : SharedPrimeGrids}
    (hMeta : grids₁.treeMetaTab = grids₂.treeMetaTab)
    {g₁ g₂ : SharedPrimeGrid} (hZ : g₁.betaZeroTab = g₂.betaZeroTab)
    (hBins : ∀ k v, g₁.bins.get k = some v → g₂.bins.get k = some v)
    (dpTab : DpRowTab) (c : FiniteCellCert) (degSlopeSci logSlopeSci : SciHi) (pPower : Nat) :
    ∀ remLen j rowIdx step acc res,
      evalRunLoop grids₁ g₁ dpTab c degSlopeSci logSlopeSci pPower remLen j rowIdx step acc = some res →
      evalRunLoop grids₂ g₂ dpTab c degSlopeSci logSlopeSci pPower remLen j rowIdx step acc = some res := by
  intro remLen
  induction remLen with
  | zero =>
    intro j rowIdx step acc res h
    exact h
  | succ rem ih =>
    intro j rowIdx step acc res h
    unfold evalRunLoop at h ⊢
    cases hbox : g₁.bins.get j with
    | none => simp [hbox] at h
    | some box =>
      rw [hbox] at h
      rw [hBins j box hbox]
      cases hrow : dpTab.get rowIdx with
      | none => simp [hrow] at h
      | some row =>
        rw [hrow] at h
        dsimp only at h ⊢
        rw [evalOrdinaryBin_of_ext hMeta hZ] at h
        cases hev : evalOrdinaryBin grids₂ g₂ c degSlopeSci logSlopeSci box j pPower row with
        | none => simp [hev] at h
        | some bHi =>
          rw [hev] at h
          exact ih (j + 1) (rowIdx + step) step (acc + bHi) res h

private theorem evalTokenList_of_ext {grids₁ grids₂ : SharedPrimeGrids}
    (hMeta : grids₁.treeMetaTab = grids₂.treeMetaTab)
    {g₁ g₂ : SharedPrimeGrid} (hZ : g₁.betaZeroTab = g₂.betaZeroTab)
    (hBins : ∀ k v, g₁.bins.get k = some v → g₂.bins.get k = some v)
    (dpTab : DpRowTab) (c : FiniteCellCert) (degSlopeSci logSlopeSci : SciHi) (pPower : Nat)
    (toks : List Nat) :
    ∀ j acc res,
      evalTokenList grids₁ g₁ dpTab c degSlopeSci logSlopeSci pPower j acc toks = some res →
      evalTokenList grids₂ g₂ dpTab c degSlopeSci logSlopeSci pPower j acc toks = some res := by
  induction toks with
  | nil =>
    intro j acc res h
    exact h
  | cons tok rest ih =>
    intro j acc res h
    unfold evalTokenList at h ⊢
    dsimp only at h ⊢
    cases hbad : ((tok % 512 == 0) || decide (tok % 512 > 32))
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hrun : evalRunLoop grids₁ g₁ dpTab c degSlopeSci logSlopeSci pPower
          (tok % 512) j (tok / 512 / 2) (tok / 512 % 2) acc with
      | none => simp [hrun] at h
      | some p =>
        rcases p with ⟨jNext, accNext⟩
        rw [hrun] at h
        rw [evalRunLoop_of_ext hMeta hZ hBins dpTab c degSlopeSci logSlopeSci pPower _ _ _ _ _ _ hrun]
        exact ih jNext accNext res h
    · simp [hbad] at h

private theorem checkWitRunTree_of_ext {grids₁ grids₂ : SharedPrimeGrids}
    (hMeta : grids₁.treeMetaTab = grids₂.treeMetaTab)
    {g₁ g₂ : SharedPrimeGrid} (hZ : g₁.betaZeroTab = g₂.betaZeroTab)
    (hBins : ∀ k v, g₁.bins.get k = some v → g₂.bins.get k = some v)
    (dpTab : DpRowTab) (c : FiniteCellCert) (degSlopeSci logSlopeSci : SciHi) (pPower : Nat)
    (t : WitRunTree) :
    ∀ j res,
      checkWitRunTree grids₁ g₁ dpTab c degSlopeSci logSlopeSci pPower j t = some res →
      checkWitRunTree grids₂ g₂ dpTab c degSlopeSci logSlopeSci pPower j t = some res := by
  induction t with
  | empty =>
    intro j res h
    exact h
  | leaf toks =>
    intro j res h
    exact evalTokenList_of_ext hMeta hZ hBins dpTab c degSlopeSci logSlopeSci pPower toks j 0 res h
  | branch l r ihl ihr =>
    intro j res h
    unfold checkWitRunTree at h ⊢
    cases hl : checkWitRunTree grids₁ g₁ dpTab c degSlopeSci logSlopeSci pPower j l with
    | none => simp [hl] at h
    | some pL =>
      rcases pL with ⟨jMid, sumL⟩
      rw [hl] at h
      rw [ihl j (jMid, sumL) hl]
      dsimp only at h ⊢
      cases hr : checkWitRunTree grids₁ g₁ dpTab c degSlopeSci logSlopeSci pPower jMid r with
      | none => simp [hr] at h
      | some pR =>
        rcases pR with ⟨jEnd, sumR⟩
        rw [hr] at h
        rw [ihr jMid (jEnd, sumR) hr]
        exact h

private theorem evalSingleEnv_of_ext {grids₁ grids₂ : SharedPrimeGrids}
    (hext : SharedGridsExtends grids₁ grids₂) (envTab : EnvTab) (mode : WeightMode)
    (envIdx : Nat) (mass logM : SciHi) :
    evalSingleEnv grids₁ envTab mode envIdx mass logM =
    evalSingleEnv grids₂ envTab mode envIdx mass logM := by
  unfold evalSingleEnv
  rw [hext.betaMoments_eq, hext.linearMoments_eq, hext.expThreeHalfDelta_eq]

private theorem evalDoubleEnv_of_ext {grids₁ grids₂ : SharedPrimeGrids}
    (hext : SharedGridsExtends grids₁ grids₂) (envTab : EnvTab) (mode : WeightMode)
    (rIdx sIdx : Nat) (mass logM : SciHi) (cap stepInv : Nat) :
    evalDoubleEnv grids₁ envTab mode rIdx sIdx mass logM cap stepInv =
    evalDoubleEnv grids₂ envTab mode rIdx sIdx mass logM cap stepInv := by
  unfold evalDoubleEnv
  rw [hext.betaMoments_eq, hext.linearMoments_eq, hext.expThreeHalfDelta_eq]

private theorem evalHybridBranch_of_ext {grids₁ grids₂ : SharedPrimeGrids}
    (hext : SharedGridsExtends grids₁ grids₂) (envTab : EnvTab) (mode : WeightMode)
    (cap stepInv : Nat) (diagFactor r1 e1 qScale : SciHi)
    (mBase mQuart mHalfBr : SciHi × SciHi) (br : HybridBranch) :
    evalHybridBranch grids₁ envTab mode cap stepInv diagFactor r1 e1 qScale mBase mQuart mHalfBr br =
    evalHybridBranch grids₂ envTab mode cap stepInv diagFactor r1 e1 qScale mBase mQuart mHalfBr br := by
  unfold evalHybridBranch
  simp only [evalSingleEnv_of_ext hext, evalDoubleEnv_of_ext hext]

private theorem evalFamilyWitness_of_ext {grids₁ grids₂ : SharedPrimeGrids}
    (hext : SharedGridsExtends grids₁ grids₂) (envTab : EnvTab) (qrTab : QrTab) (mode : WeightMode)
    (g : SwitchGroupCert) (stepInv : Nat) (f : FamilyWitness) :
    evalFamilyWitness grids₁ envTab qrTab mode g stepInv f =
    evalFamilyWitness grids₂ envTab qrTab mode g stepInv f := by
  cases f <;> unfold evalFamilyWitness <;>
    simp only [evalSingleEnv_of_ext hext, evalDoubleEnv_of_ext hext, evalHybridBranch_of_ext hext]

private theorem foldFamilies_of_ext {grids₁ grids₂ : SharedPrimeGrids}
    (hext : SharedGridsExtends grids₁ grids₂) (envTab : EnvTab) (qrTab : QrTab) (mode : WeightMode)
    (g : SwitchGroupCert) (stepInv : Nat) (fs : List FamilyWitness) :
    ∀ accSci accEx,
      foldFamilies grids₁ envTab qrTab mode g stepInv fs accSci accEx =
      foldFamilies grids₂ envTab qrTab mode g stepInv fs accSci accEx := by
  induction fs with
  | nil => intro accSci accEx; rfl
  | cons f rest ih =>
    intro accSci accEx
    unfold foldFamilies
    rw [evalFamilyWitness_of_ext hext]
    cases evalFamilyWitness grids₂ envTab qrTab mode g stepInv f with
    | none => rfl
    | some p => exact ih (accSci.add p.1) (accEx + p.2)

private theorem evalSwitchGroup_of_ext {grids₁ grids₂ : SharedPrimeGrids}
    (hext : SharedGridsExtends grids₁ grids₂) (envTab : EnvTab) (qrTab : QrTab)
    (c : FiniteCellCert) (g : SwitchGroupCert) :
    evalSwitchGroup grids₁ envTab qrTab c g = evalSwitchGroup grids₂ envTab qrTab c g := by
  unfold evalSwitchGroup
  simp only [foldFamilies_of_ext hext]

private theorem foldSwitchGroups_of_ext {grids₁ grids₂ : SharedPrimeGrids}
    (hext : SharedGridsExtends grids₁ grids₂) (envTab : EnvTab) (qrTab : QrTab)
    (c : FiniteCellCert) (gs : List SwitchGroupCert) :
    ∀ mAcc rAcc eAcc,
      foldSwitchGroups grids₁ envTab qrTab c gs mAcc rAcc eAcc =
      foldSwitchGroups grids₂ envTab qrTab c gs mAcc rAcc eAcc := by
  induction gs with
  | nil => intro m r e; rfl
  | cons g rest ih =>
    intro m r e
    unfold foldSwitchGroups
    rw [evalSwitchGroup_of_ext hext]
    cases evalSwitchGroup grids₂ envTab qrTab c g with
    | none => rfl
    | some t => exact ih (m + t.1) (r + t.2.1) (e + t.2.2)

private theorem ite_false_eq_true {P : Prop} [Decidable P] {b : Bool}
    (h : (if P then false else b) = true) : ¬ P ∧ b = true := by
  by_cases hP : P
  · simp [hP] at h
  · simp only [hP, ↓reduceIte] at h
    exact ⟨hP, h⟩

private theorem ite_false_mono {P : Prop} [Decidable P] {b₁ b₂ : Bool}
    (h : (if P then false else b₁) = true) (himp : b₁ = true → b₂ = true) :
    (if P then false else b₂) = true := by
  rcases ite_false_eq_true h with ⟨hP, hb₁⟩
  simp only [hP, ↓reduceIte]
  exact himp hb₁

/-- `checkCellCert` is preserved when extending `SharedPrimeGrids` with additional prime bins. -/
theorem checkCellCert_of_ext {grids₁ grids₂ : SharedPrimeGrids}
    (hext : SharedGridsExtends grids₁ grids₂) (heads : SharedFoldedHeads)
    (dpTab : DpRowTab) (envTab : EnvTab) (qrTab : QrTab) (c : FiniteCellCert)
    (h : checkCellCert grids₁ heads dpTab envTab qrTab c = true) :
    checkCellCert grids₂ heads dpTab envTab qrTab c = true := by
  unfold checkCellCert at h ⊢
  refine ite_false_mono h fun h => ?_
  refine ite_false_mono h fun h => ?_
  refine ite_false_mono h fun h => ?_
  refine ite_false_mono h fun h => ?_
  refine ite_false_mono h fun h => ?_
  refine ite_false_mono h fun h => ?_
  refine ite_false_mono h fun h => ?_
  refine ite_false_mono h fun h => ?_
  refine ite_false_mono h fun h => ?_
  refine ite_false_mono h fun h => ?_
  refine ite_false_mono h fun h => ?_
  cases hfg : findPrimeGrid grids₁ c.stepInv with
  | none => simp [hfg] at h
  | some g₁ =>
    rw [hfg] at h
    rcases hext.grid_ext c.stepInv g₁ hfg with ⟨g₂, hfg₂, hZ, hBins⟩
    rw [hfg₂]
    dsimp only at h ⊢
    refine ite_false_mono h fun h => ?_
    refine ite_false_mono h fun h => ?_
    refine ite_false_mono h fun h => ?_
    have hcoeff : ∀ k, ordCoeffAt g₁ c k = ordCoeffAt g₂ c k := by
      intro k; unfold ordCoeffAt; rw [hZ]
    change (match (_ : Option Int) with | none => false | some _ => _) = true at h ⊢
    simp only [hcoeff] at h
    split at h
    · simp at h
    · rename_i lowerCharge hlc
      clear hlc
      change (match (_ : Option (Nat × Int)) with | none => false | some (_, _) => _) = true at h ⊢
      split at h
      · simp at h
      · rename_i jEndFirst firstSum hfw
        rw [checkWitRunTree_of_ext hext.treeMetaTab_eq hZ hBins dpTab c _ _ 1 c.firstWits _ _ hfw]
        dsimp only
        refine ite_false_mono h fun h => ?_
        change (if _ then false else _) = true at h ⊢
        refine ite_false_mono h fun h => ?_
        split at h
        · simp at h
        · rename_i jEndSq sqSum hsw
          rw [checkWitRunTree_of_ext hext.treeMetaTab_eq hZ hBins dpTab c _ _ 2 c.squareWits _ _ hsw]
          dsimp only
          refine ite_false_mono h fun h => ?_
          change (match (_ : Option (Int × Int × Int)) with | none => false | some (_, _, _) => _) = true at h ⊢
          rw [foldSwitchGroups_of_ext hext] at h
          exact h

private theorem checkCellList_loop_of_ext {grids₁ grids₂ : SharedPrimeGrids}
    (hext : SharedGridsExtends grids₁ grids₂) (heads : SharedFoldedHeads)
    (dpTab : DpRowTab) (envTab : EnvTab) (qrTab : QrTab) (rN rD : Nat)
    (rest : List FiniteCellCert) :
    ∀ prev,
      checkCellList.loop grids₁ heads dpTab envTab qrTab rN rD prev rest = true →
      checkCellList.loop grids₂ heads dpTab envTab qrTab rN rD prev rest = true := by
  induction rest with
  | nil =>
    intro prev h
    simp only [checkCellList.loop, Bool.and_eq_true] at h ⊢
    exact ⟨checkCellCert_of_ext hext heads dpTab envTab qrTab prev h.1, h.2⟩
  | cons nxt tail ih =>
    intro prev h
    simp only [checkCellList.loop, Bool.and_eq_true] at h ⊢
    exact ⟨⟨checkCellCert_of_ext hext heads dpTab envTab qrTab prev h.1.1, h.1.2⟩, ih nxt h.2⟩

theorem checkCellList_of_ext {grids₁ grids₂ : SharedPrimeGrids}
    (hext : SharedGridsExtends grids₁ grids₂) (heads : SharedFoldedHeads)
    (dpTab : DpRowTab) (envTab : EnvTab) (qrTab : QrTab) (lN lD rN rD : Nat)
    (certs : List FiniteCellCert)
    (h : checkCellList grids₁ heads dpTab envTab qrTab lN lD rN rD certs = true) :
    checkCellList grids₂ heads dpTab envTab qrTab lN lD rN rD certs = true := by
  cases certs with
  | nil => simp [checkCellList] at h
  | cons c₀ rest =>
    simp only [checkCellList, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, checkCellList_loop_of_ext hext heads dpTab envTab qrTab rN rD rest c₀ h.2⟩

theorem checkFiniteChunk_of_ext {grids₁ grids₂ : SharedPrimeGrids}
    (hext : SharedGridsExtends grids₁ grids₂) (heads : SharedFoldedHeads) (ch : FiniteChunk)
    (h : checkFiniteChunk grids₁ heads ch = true) :
    checkFiniteChunk grids₂ heads ch = true := by
  simp only [checkFiniteChunk, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, checkCellList_of_ext hext heads ch.dpTab ch.envTab ch.qrTab ch.aNum ch.aDen ch.bNum ch.bDen ch.certs h.2⟩

private theorem checkChunkCover_loop_of_ext {grids₁ grids₂ : SharedPrimeGrids}
    (hext : SharedGridsExtends grids₁ grids₂) (heads : SharedFoldedHeads) (rN rD : Nat)
    (rest : List FiniteChunk) :
    ∀ prev,
      checkChunkCover.loop grids₁ heads rN rD prev rest = true →
      checkChunkCover.loop grids₂ heads rN rD prev rest = true := by
  induction rest with
  | nil =>
    intro prev h
    simp only [checkChunkCover.loop, Bool.and_eq_true] at h ⊢
    exact ⟨checkFiniteChunk_of_ext hext heads prev h.1, h.2⟩
  | cons nxt tail ih =>
    intro prev h
    simp only [checkChunkCover.loop, Bool.and_eq_true] at h ⊢
    exact ⟨⟨checkFiniteChunk_of_ext hext heads prev h.1.1, h.1.2⟩, ih nxt h.2⟩

theorem checkChunkCover_of_ext {grids₁ grids₂ : SharedPrimeGrids}
    (hext : SharedGridsExtends grids₁ grids₂) (heads : SharedFoldedHeads)
    (lN lD rN rD : Nat) (chunks : List FiniteChunk)
    (h : checkChunkCover grids₁ heads lN lD rN rD chunks = true) :
    checkChunkCover grids₂ heads lN lD rN rD chunks = true := by
  cases chunks with
  | nil => simp [checkChunkCover] at h
  | cons ch₀ rest =>
    simp only [checkChunkCover, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, checkChunkCover_loop_of_ext hext heads rN rD rest ch₀ h.2⟩

/-- `sharedGridsExt` strictly extends `sharedGrids` (`stepInv ∈ {16, 8, 4, 2}` identical,
`stepInv = 1` extended from `304` bins to `[922, 3685]` with bit-exact prefix match). -/
theorem sharedGrids_extends_ext : SharedGridsExtends sharedGrids sharedGridsExt where
  betaMoments_eq := rfl
  linearMoments_eq := rfl
  expThreeHalfDelta_eq := rfl
  treeMetaTab_eq := rfl
  grid_ext := by
    intro si g₁ hfg
    unfold findPrimeGrid sharedGrids at hfg
    dsimp only at hfg
    simp only [List.find?] at hfg
    unfold findPrimeGrid sharedGridsExt
    dsimp only
    simp only [List.find?]
    have hs16 : SharedDataInternal.sharedGrid16.stepInv = 16 := rfl
    have hs8  : SharedDataInternal.sharedGrid8.stepInv  = 8  := rfl
    have hs4  : SharedDataInternal.sharedGrid4.stepInv  = 4  := rfl
    have hs2  : SharedDataInternal.sharedGrid2.stepInv  = 2  := rfl
    have hs1  : SharedDataInternal.sharedGrid1.stepInv  = 1  := rfl
    have hse1 : sharedGridExt1.stepInv = 1 := rfl
    rw [hs16, hs8, hs4, hs2, hs1] at hfg
    rw [hs16, hs8, hs4, hs2, hse1]
    cases h16 : (16 == si)
    · simp only [h16] at hfg ⊢
      cases h8 : (8 == si)
      · simp only [h8] at hfg ⊢
        cases h4 : (4 == si)
        · simp only [h4] at hfg ⊢
          cases h2 : (2 == si)
          · simp only [h2] at hfg ⊢
            cases h1 : (1 == si)
            · simp [h1] at hfg
            · simp only [h1, Option.some.injEq] at hfg ⊢
              subst hfg
              exact ⟨sharedGridExt1, rfl, rfl, BinTab.extends_sound sharedGrid1_bins_extends_ext⟩
          · simp only [h2, Option.some.injEq] at hfg ⊢
            subst hfg
            exact ⟨_, rfl, rfl, fun _ _ h => h⟩
        · simp only [h4, Option.some.injEq] at hfg ⊢
          subst hfg
          exact ⟨_, rfl, rfl, fun _ _ h => h⟩
      · simp only [h8, Option.some.injEq] at hfg ⊢
        subst hfg
        exact ⟨_, rfl, rfl, fun _ _ h => h⟩
    · simp only [h16, Option.some.injEq] at hfg ⊢
      subst hfg
      exact ⟨_, rfl, rfl, fun _ _ h => h⟩

private theorem checkChunkCover_loop_append {grids : SharedPrimeGrids} {heads : SharedFoldedHeads}
    {mN mD rN rD : Nat} (hmD : mD ≠ 0)
    (prev : FiniteChunk) (tl : List FiniteChunk)
    (ch₂ : FiniteChunk) (tl₂ : List FiniteChunk)
    (h₁ : checkChunkCover.loop grids heads mN mD prev tl = true)
    (halign : ch₂.aNum * mD = mN * ch₂.aDen)
    (h₂ : checkChunkCover.loop grids heads rN rD ch₂ tl₂ = true) :
    checkChunkCover.loop grids heads rN rD prev (tl ++ ch₂ :: tl₂) = true := by
  induction tl generalizing prev with
  | nil =>
    simp only [checkChunkCover.loop, List.nil_append, Bool.and_eq_true, beq_iff_eq] at h₁ ⊢
    refine ⟨⟨h₁.1, ?_⟩, h₂⟩
    have hc : prev.bNum * ch₂.aDen * mD = ch₂.aNum * prev.bDen * mD := by
      calc
        prev.bNum * ch₂.aDen * mD = prev.bNum * (ch₂.aDen * mD) := by rw [Nat.mul_assoc]
        _ = prev.bNum * (mD * ch₂.aDen) := by rw [Nat.mul_comm ch₂.aDen mD]
        _ = (prev.bNum * mD) * ch₂.aDen := by rw [Nat.mul_assoc]
        _ = (mN * prev.bDen) * ch₂.aDen := by rw [h₁.2]
        _ = mN * (prev.bDen * ch₂.aDen) := by rw [Nat.mul_assoc]
        _ = mN * (ch₂.aDen * prev.bDen) := by rw [Nat.mul_comm prev.bDen ch₂.aDen]
        _ = (mN * ch₂.aDen) * prev.bDen := by rw [Nat.mul_assoc]
        _ = (ch₂.aNum * mD) * prev.bDen := by rw [halign]
        _ = ch₂.aNum * (mD * prev.bDen) := by rw [Nat.mul_assoc]
        _ = ch₂.aNum * (prev.bDen * mD) := by rw [Nat.mul_comm mD prev.bDen]
        _ = ch₂.aNum * prev.bDen * mD := by rw [Nat.mul_assoc]
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hmD) hc
  | cons nxt rest ih =>
    simp only [checkChunkCover.loop, List.cons_append, Bool.and_eq_true] at h₁ ⊢
    exact ⟨h₁.1, ih nxt h₁.2⟩

/-- Concatenation theorem for contiguous verified `FiniteChunk` covers. -/
theorem checkChunkCover_append {grids : SharedPrimeGrids} {heads : SharedFoldedHeads}
    {lN lD mN mD rN rD : Nat} (hmD : mD ≠ 0)
    {cs₁ cs₂ : List FiniteChunk}
    (h₁ : checkChunkCover grids heads lN lD mN mD cs₁ = true)
    (h₂ : checkChunkCover grids heads mN mD rN rD cs₂ = true) :
    checkChunkCover grids heads lN lD rN rD (cs₁ ++ cs₂) = true := by
  cases cs₁ with
  | nil => simp [checkChunkCover] at h₁
  | cons ch₁ tl₁ =>
    cases cs₂ with
    | nil => simp [checkChunkCover] at h₂
    | cons ch₂ tl₂ =>
      simp only [checkChunkCover, List.cons_append, Bool.and_eq_true, beq_iff_eq] at h₁ h₂ ⊢
      exact ⟨h₁.1, checkChunkCover_loop_append hmD ch₁ tl₁ ch₂ tl₂ h₁.2 h₂.1 h₂.2⟩

/-- Extension chunk list covering `[922, 3685]` (`10 ^ 1600 < exp 3685`). -/
def extChunks : List FiniteChunk := [chunk17, chunk18]

/-- Complete contiguous chunk list covering `[4283 / 100, 3685]` (`Chunk01 .. Chunk18`). -/
abbrev allChunksTo3685 : List FiniteChunk := allChunks ++ extChunks

/-- Verified `[922, 3685]` plain-linear certificate cover. -/
theorem cover_922_to_3685_valid :
    checkChunkCover sharedGridsExt sharedHeads 922 1 3685 1 extChunks = true :=
  checkChunkCover_cons chunk17_valid (checkChunkCover_singleton (by decide) chunk18_valid (by decide))

/-- Verified `[4283 / 100, 922]` cover lifted monotonically to `sharedGridsExt`. -/
theorem cover_42p83_to_922_ext_valid :
    checkChunkCover sharedGridsExt sharedHeads 4283 100 922 1 allChunks = true :=
  checkChunkCover_of_ext sharedGrids_extends_ext sharedHeads 4283 100 922 1 allChunks coverFrom01

/-- Complete unified zero-gap verified cover spanning `[4283 / 100, 3685]` (`Chunk01 .. Chunk18`). -/
theorem cover_42p83_to_3685_valid :
    checkTreeTable sharedTreeEntries sharedGridsExt.treeMetaTab = true ∧
    checkChunkCover sharedGridsExt sharedHeads 4283 100 3685 1 allChunksTo3685 = true :=
  ⟨sharedTrees_valid,
   checkChunkCover_append (Nat.succ_ne_zero 0) cover_42p83_to_922_ext_valid cover_922_to_3685_valid⟩

/-! ## Part 3: Real-Interval Extraction & `finite_cover_sound_of_cell_sound` -/

private theorem div_eq_div_of_mul_eq_nat {a b c d : ℕ} (hb : 0 < b) (hd : 0 < d)
    (h : a * d = c * b) : (a : ℝ) / (b : ℝ) = (c : ℝ) / (d : ℝ) := by
  have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [div_eq_div_iff hbR hdR]
  exact_mod_cast h

/-- Every cell passing `checkCellCert` has strictly positive denominators and strictly positive
`netMarginLo`. -/
theorem checkCellCert_den_and_margin_pos {grids : SharedPrimeGrids} {heads : SharedFoldedHeads}
    {dpTab : DpRowTab} {envTab : EnvTab} {qrTab : QrTab} {c : FiniteCellCert}
    (h : checkCellCert grids heads dpTab envTab qrTab c = true) :
    0 < c.aDen ∧ 0 < c.bDen ∧ 0 < c.netMarginLo := by
  unfold checkCellCert at h
  rcases ite_false_eq_true h with ⟨h0, h⟩
  simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h0
  have haDen : 0 < c.aDen := Nat.pos_of_ne_zero h0.1.1.1
  have hbDen : 0 < c.bDen := Nat.pos_of_ne_zero h0.1.1.2
  refine ⟨haDen, hbDen, ?_⟩
  rcases ite_false_eq_true h with ⟨_, h⟩
  rcases ite_false_eq_true h with ⟨_, h⟩
  rcases ite_false_eq_true h with ⟨_, h⟩
  rcases ite_false_eq_true h with ⟨_, h⟩
  rcases ite_false_eq_true h with ⟨_, h⟩
  rcases ite_false_eq_true h with ⟨_, h⟩
  rcases ite_false_eq_true h with ⟨_, h⟩
  rcases ite_false_eq_true h with ⟨_, h⟩
  rcases ite_false_eq_true h with ⟨_, h⟩
  rcases ite_false_eq_true h with ⟨_, h⟩
  split at h
  · simp at h
  · rcases ite_false_eq_true h with ⟨_, h⟩
    rcases ite_false_eq_true h with ⟨_, h⟩
    rcases ite_false_eq_true h with ⟨_, h⟩
    change (match (_ : Option Int) with | none => false | some _ => _) = true at h
    split at h
    · simp at h
    · change (match (_ : Option (Nat × Int)) with | none => false | some (_, _) => _) = true at h
      split at h
      · simp at h
      · rcases ite_false_eq_true h with ⟨_, h⟩
        change (if _ then false else _) = true at h
        rcases ite_false_eq_true h with ⟨_, h⟩
        split at h
        · simp at h
        · rcases ite_false_eq_true h with ⟨_, h⟩
          change (match (_ : Option (Int × Int × Int)) with | none => false | some (_, _, _) => _) = true at h
          split at h
          · simp at h
          · change (if _ then false else _) = true at h
            rcases ite_false_eq_true h with ⟨hne, h⟩
            simp only [bne_iff_ne, ne_eq, not_not] at hne
            change (bltInt 0 _ && bltInt 0 _) = true at h
            simp only [Bool.and_eq_true, bltInt_eq, decide_eq_true_eq] at h
            rw [hne]
            exact h.1

private theorem checkCellCert_head_of_loop {grids : SharedPrimeGrids} {heads : SharedFoldedHeads}
    {dpTab : DpRowTab} {envTab : EnvTab} {qrTab : QrTab} {rN rD : Nat}
    (prev : FiniteCellCert) (rest : List FiniteCellCert)
    (hloop : checkCellList.loop grids heads dpTab envTab qrTab rN rD prev rest = true) :
    checkCellCert grids heads dpTab envTab qrTab prev = true := by
  cases rest with
  | nil =>
    simp only [checkCellList.loop, Bool.and_eq_true] at hloop
    exact hloop.1
  | cons nxt tail =>
    simp only [checkCellList.loop, Bool.and_eq_true] at hloop
    exact hloop.1.1

private theorem exists_cert_of_checkCellList_loop {grids : SharedPrimeGrids}
    {heads : SharedFoldedHeads} {dpTab : DpRowTab} {envTab : EnvTab} {qrTab : QrTab}
    {rN rD : ℕ} (hrD : 0 < rD)
    (prev : FiniteCellCert) (rest : List FiniteCellCert)
    (hloop : checkCellList.loop grids heads dpTab envTab qrTab rN rD prev rest = true)
    {x : ℝ}
    (hxL : (prev.aNum : ℝ) / (prev.aDen : ℝ) ≤ x)
    (hxR : x ≤ (rN : ℝ) / (rD : ℝ)) :
    ∃ c ∈ prev :: rest,
      checkCellCert grids heads dpTab envTab qrTab c = true ∧
      0 < c.netMarginLo ∧
      (c.aNum : ℝ) / (c.aDen : ℝ) ≤ x ∧
      x ≤ (c.bNum : ℝ) / (c.bDen : ℝ) := by
  induction rest generalizing prev with
  | nil =>
    simp only [checkCellList.loop, Bool.and_eq_true, beq_iff_eq] at hloop
    rcases hloop with ⟨hcert, hright⟩
    have hprops := checkCellCert_den_and_margin_pos hcert
    have hEq := div_eq_div_of_mul_eq_nat hprops.2.1 hrD hright
    exact ⟨prev, List.mem_cons_self, hcert, hprops.2.2, hxL, hxR.trans_eq hEq.symm⟩
  | cons nxt tail ih =>
    simp only [checkCellList.loop, Bool.and_eq_true, beq_iff_eq] at hloop
    rcases hloop with ⟨⟨hcert, hlink⟩, hnext⟩
    have hprops := checkCellCert_den_and_margin_pos hcert
    rcases le_or_gt x ((prev.bNum : ℝ) / (prev.bDen : ℝ)) with hxLe | hxGt
    · exact ⟨prev, List.mem_cons_self, hcert, hprops.2.2, hxL, hxLe⟩
    · have hnxt_cert := checkCellCert_head_of_loop nxt tail hnext
      have hnxt_props := checkCellCert_den_and_margin_pos hnxt_cert
      have hEq := div_eq_div_of_mul_eq_nat hprops.2.1 hnxt_props.1 hlink
      have hxNxt : (nxt.aNum : ℝ) / (nxt.aDen : ℝ) ≤ x := hEq ▸ hxGt.le
      rcases ih nxt hnext hxNxt with ⟨c, hcMem, hcCert, hcNet, hcA, hcB⟩
      exact ⟨c, List.mem_cons_of_mem prev hcMem, hcCert, hcNet, hcA, hcB⟩

theorem exists_cert_of_checkCellList {grids : SharedPrimeGrids} {heads : SharedFoldedHeads}
    {dpTab : DpRowTab} {envTab : EnvTab} {qrTab : QrTab}
    {lN lD rN rD : ℕ} (hlD : 0 < lD) (hrD : 0 < rD)
    {certs : List FiniteCellCert}
    (hlist : checkCellList grids heads dpTab envTab qrTab lN lD rN rD certs = true)
    {x : ℝ}
    (hxL : (lN : ℝ) / (lD : ℝ) ≤ x)
    (hxR : x ≤ (rN : ℝ) / (rD : ℝ)) :
    ∃ c ∈ certs,
      checkCellCert grids heads dpTab envTab qrTab c = true ∧
      0 < c.netMarginLo ∧
      (c.aNum : ℝ) / (c.aDen : ℝ) ≤ x ∧
      x ≤ (c.bNum : ℝ) / (c.bDen : ℝ) := by
  cases certs with
  | nil => simp [checkCellList] at hlist
  | cons c₀ rest =>
    simp only [checkCellList, Bool.and_eq_true, beq_iff_eq] at hlist
    rcases hlist with ⟨hleft, hloop⟩
    have hc0_cert := checkCellCert_head_of_loop c₀ rest hloop
    have hc0_props := checkCellCert_den_and_margin_pos hc0_cert
    have hEq := div_eq_div_of_mul_eq_nat hc0_props.1 hlD hleft
    have hx0 : (c₀.aNum : ℝ) / (c₀.aDen : ℝ) ≤ x := hEq.symm ▸ hxL
    exact exists_cert_of_checkCellList_loop hrD c₀ rest hloop hx0 hxR

private theorem checkFiniteChunk_props {grids : SharedPrimeGrids} {heads : SharedFoldedHeads}
    {ch : FiniteChunk} (h : checkFiniteChunk grids heads ch = true) :
    0 < ch.aDen ∧ 0 < ch.bDen ∧
    checkCellList grids heads ch.dpTab ch.envTab ch.qrTab ch.aNum ch.aDen ch.bNum ch.bDen ch.certs = true := by
  simp only [checkFiniteChunk, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  exact ⟨Nat.pos_of_ne_zero h.1.1, Nat.pos_of_ne_zero h.1.2, h.2⟩

private theorem checkFiniteChunk_head_of_loop {grids : SharedPrimeGrids} {heads : SharedFoldedHeads}
    {rN rD : Nat} (prev : FiniteChunk) (rest : List FiniteChunk)
    (hloop : checkChunkCover.loop grids heads rN rD prev rest = true) :
    checkFiniteChunk grids heads prev = true := by
  cases rest with
  | nil =>
    simp only [checkChunkCover.loop, Bool.and_eq_true] at hloop
    exact hloop.1
  | cons nxt tail =>
    simp only [checkChunkCover.loop, Bool.and_eq_true] at hloop
    exact hloop.1.1

private theorem exists_valid_cell_of_checkChunkCover_loop {grids : SharedPrimeGrids}
    {heads : SharedFoldedHeads} {rN rD : ℕ} (hrD : 0 < rD)
    (prev : FiniteChunk) (rest : List FiniteChunk)
    (hloop : checkChunkCover.loop grids heads rN rD prev rest = true)
    {x : ℝ}
    (hxL : (prev.aNum : ℝ) / (prev.aDen : ℝ) ≤ x)
    (hxR : x ≤ (rN : ℝ) / (rD : ℝ)) :
    ∃ ch ∈ prev :: rest, ∃ c ∈ ch.certs,
      checkCellCert grids heads ch.dpTab ch.envTab ch.qrTab c = true ∧
      0 < c.netMarginLo ∧
      (c.aNum : ℝ) / (c.aDen : ℝ) ≤ x ∧
      x ≤ (c.bNum : ℝ) / (c.bDen : ℝ) := by
  induction rest generalizing prev with
  | nil =>
    simp only [checkChunkCover.loop, Bool.and_eq_true, beq_iff_eq] at hloop
    rcases hloop with ⟨hch, hright⟩
    rcases checkFiniteChunk_props hch with ⟨haD, hbD, hlist⟩
    have hEq := div_eq_div_of_mul_eq_nat hbD hrD hright
    rcases exists_cert_of_checkCellList haD hbD hlist hxL (hxR.trans_eq hEq.symm) with
      ⟨c, hcMem, hcCert, hcNet, hcA, hcB⟩
    exact ⟨prev, List.mem_cons_self, c, hcMem, hcCert, hcNet, hcA, hcB⟩
  | cons nxt tail ih =>
    simp only [checkChunkCover.loop, Bool.and_eq_true, beq_iff_eq] at hloop
    rcases hloop with ⟨⟨hch, hlink⟩, hnext⟩
    rcases checkFiniteChunk_props hch with ⟨haD, hbD, hlist⟩
    rcases le_or_gt x ((prev.bNum : ℝ) / (prev.bDen : ℝ)) with hxLe | hxGt
    · rcases exists_cert_of_checkCellList haD hbD hlist hxL hxLe with
        ⟨c, hcMem, hcCert, hcNet, hcA, hcB⟩
      exact ⟨prev, List.mem_cons_self, c, hcMem, hcCert, hcNet, hcA, hcB⟩
    · have hnxt_ch := checkFiniteChunk_head_of_loop nxt tail hnext
      rcases checkFiniteChunk_props hnxt_ch with ⟨hnaD, _, _⟩
      have hEq := div_eq_div_of_mul_eq_nat hbD hnaD hlink
      have hxNxt : (nxt.aNum : ℝ) / (nxt.aDen : ℝ) ≤ x := hEq ▸ hxGt.le
      rcases ih nxt hnext hxNxt with ⟨ch, hchMem, c, hcMem, hcCert, hcNet, hcA, hcB⟩
      exact ⟨ch, List.mem_cons_of_mem prev hchMem, c, hcMem, hcCert, hcNet, hcA, hcB⟩

/-- Every real `x ∈ [leftNum / leftDen, rightNum / rightDen]` covered by a verified
`checkChunkCover` belongs to some verified cell `c` with `0 < c.netMarginLo`. -/
theorem exists_valid_cell_of_checkChunkCover {grids : SharedPrimeGrids} {heads : SharedFoldedHeads}
    {leftNum leftDen rightNum rightDen : ℕ} (hleftDen : 0 < leftDen) (hrightDen : 0 < rightDen)
    {chunks : List FiniteChunk}
    (hCover : checkChunkCover grids heads leftNum leftDen rightNum rightDen chunks = true)
    {x : ℝ}
    (hxL : (leftNum : ℝ) / (leftDen : ℝ) ≤ x)
    (hxR : x ≤ (rightNum : ℝ) / (rightDen : ℝ)) :
    ∃ ch ∈ chunks, ∃ c ∈ ch.certs,
      checkCellCert grids heads ch.dpTab ch.envTab ch.qrTab c = true ∧
      0 < c.netMarginLo ∧
      (c.aNum : ℝ) / (c.aDen : ℝ) ≤ x ∧
      x ≤ (c.bNum : ℝ) / (c.bDen : ℝ) := by
  cases chunks with
  | nil => simp [checkChunkCover] at hCover
  | cons ch₀ rest =>
    simp only [checkChunkCover, Bool.and_eq_true, beq_iff_eq] at hCover
    rcases hCover with ⟨hleft, hloop⟩
    have hch0 := checkFiniteChunk_head_of_loop ch₀ rest hloop
    rcases checkFiniteChunk_props hch0 with ⟨haD, _, _⟩
    have hEq := div_eq_div_of_mul_eq_nat haD hleftDen hleft
    have hx0 : (ch₀.aNum : ℝ) / (ch₀.aDen : ℝ) ≤ x := hEq.symm ▸ hxL
    exact exists_valid_cell_of_checkChunkCover_loop hrightDen ch₀ rest hloop hx0 hxR

/-- Master finite-cover soundness bridge: given ANY verified `checkChunkCover` on
`[leftNum / leftDen, rightNum / rightDen]` and a single-cell soundness theorem `hCellSound`,
every even `N` with `leftNum / leftDen ≤ Real.log N ≤ rightNum / rightDen` admits a Chen `1 + 2`
representation `N = p + m` with `p.Prime`, `0 < m`, and `Ω m ≤ 2`. -/
theorem finite_cover_sound_of_cell_sound
    (grids : SharedPrimeGrids) (heads : SharedFoldedHeads)
    (leftNum leftDen rightNum rightDen : ℕ)
    (hleftDen : 0 < leftDen) (hrightDen : 0 < rightDen)
    (chunks : List FiniteChunk)
    (hCover : checkChunkCover grids heads leftNum leftDen rightNum rightDen chunks = true)
    (hCellSound : ∀ ch ∈ chunks, ∀ c ∈ ch.certs,
      checkCellCert grids heads ch.dpTab ch.envTab ch.qrTab c = true →
      0 < c.netMarginLo →
      ∀ N : ℕ, Even N →
        (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ) →
        Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ) →
        ∃ p m : ℕ, p.Prime ∧ 0 < m ∧ N = p + m ∧ Ω m ≤ 2) :
    ∀ N : ℕ, Even N →
      (leftNum : ℝ) / (leftDen : ℝ) ≤ Real.log (N : ℝ) →
      Real.log (N : ℝ) ≤ (rightNum : ℝ) / (rightDen : ℝ) →
      ∃ p m : ℕ, p.Prime ∧ 0 < m ∧ N = p + m ∧ Ω m ≤ 2 := by
  intro N hEven hL hR
  rcases exists_valid_cell_of_checkChunkCover hleftDen hrightDen hCover hL hR with
    ⟨ch, hchMem, c, hcMem, hcCert, hcNet, hcA, hcB⟩
  exact hCellSound ch hchMem c hcMem hcCert hcNet N hEven hcA hcB

/-- Convenience wrapper for a global single-cell soundness theorem quantified over all
`(dpTab, envTab, qrTab, c)`. -/
theorem finite_cover_sound_of_global_cell_sound
    (grids : SharedPrimeGrids) (heads : SharedFoldedHeads)
    (leftNum leftDen rightNum rightDen : ℕ)
    (hleftDen : 0 < leftDen) (hrightDen : 0 < rightDen)
    (chunks : List FiniteChunk)
    (hCover : checkChunkCover grids heads leftNum leftDen rightNum rightDen chunks = true)
    (hCellSound : ∀ dpTab envTab qrTab c,
      checkCellCert grids heads dpTab envTab qrTab c = true →
      0 < c.netMarginLo →
      ∀ N : ℕ, Even N →
        (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ) →
        Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ) →
        ∃ p m : ℕ, p.Prime ∧ 0 < m ∧ N = p + m ∧ Ω m ≤ 2) :
    ∀ N : ℕ, Even N →
      (leftNum : ℝ) / (leftDen : ℝ) ≤ Real.log (N : ℝ) →
      Real.log (N : ℝ) ≤ (rightNum : ℝ) / (rightDen : ℝ) →
      ∃ p m : ℕ, p.Prime ∧ 0 < m ∧ N = p + m ∧ Ω m ≤ 2 :=
  finite_cover_sound_of_cell_sound grids heads leftNum leftDen rightNum rightDen
    hleftDen hrightDen chunks hCover
    (fun ch _ c _ => hCellSound ch.dpTab ch.envTab ch.qrTab c)

/-! ## Part 4: Wired End-to-End `[4 * 10^18, 10^1600]` & `[4 * 10^18, 10^400]` Bridges -/

/-- End-to-end `[4 * 10^18, 10^1600]` bridge using the unified `[4283/100, 3685]` cover
(`Chunk01..Chunk18` on `sharedGridsExt`). -/
theorem finite_slab_4e18_to_1e1600_of_cell_sound
    (hCellSound : ∀ ch ∈ allChunksTo3685, ∀ c ∈ ch.certs,
      checkCellCert sharedGridsExt sharedHeads ch.dpTab ch.envTab ch.qrTab c = true →
      0 < c.netMarginLo →
      ∀ N : ℕ, Even N →
        (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ) →
        Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ) →
        ∃ p m : ℕ, p.Prime ∧ 0 < m ∧ N = p + m ∧ Ω m ≤ 2) :
    ∀ N : ℕ, 4 * 10 ^ 18 ≤ N → N ≤ 10 ^ 1600 → Even N →
      ∃ p m : ℕ, p.Prime ∧ 0 < m ∧ N = p + m ∧ Ω m ≤ 2 := by
  intro N hlo hhi hEven
  have hL : ((4283 : ℕ) : ℝ) / ((100 : ℕ) : ℝ) ≤ Real.log (N : ℝ) := by
    simpa only [Nat.cast_ofNat] using log_ge_42p83_of_ge_4e18 hlo
  have hR : Real.log (N : ℝ) ≤ ((3685 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) := by
    simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using log_le_3685_of_le_1e1600 hhi
  exact finite_cover_sound_of_cell_sound sharedGridsExt sharedHeads 4283 100 3685 1
    (by decide) (by decide) allChunksTo3685 cover_42p83_to_3685_valid.2 hCellSound N hEven hL hR

/-- Global-hypothesis `[4 * 10^18, 10^1600]` bridge snapping directly onto any single-cell
soundness theorem proved for `sharedGridsExt` & `sharedHeads`. -/
theorem finite_slab_4e18_to_1e1600_of_global_cell_sound
    (hCellSound : ∀ dpTab envTab qrTab c,
      checkCellCert sharedGridsExt sharedHeads dpTab envTab qrTab c = true →
      0 < c.netMarginLo →
      ∀ N : ℕ, Even N →
        (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ) →
        Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ) →
        ∃ p m : ℕ, p.Prime ∧ 0 < m ∧ N = p + m ∧ Ω m ≤ 2) :
    ∀ N : ℕ, 4 * 10 ^ 18 ≤ N → N ≤ 10 ^ 1600 → Even N →
      ∃ p m : ℕ, p.Prime ∧ 0 < m ∧ N = p + m ∧ Ω m ≤ 2 :=
  finite_slab_4e18_to_1e1600_of_cell_sound
    (fun ch _ c _ => hCellSound ch.dpTab ch.envTab ch.qrTab c)

/-- Two-stage `[4 * 10^18, 10^1600]` bridge keeping `[4283/100, 922]` (`sharedGrids`) and
`[922, 3685]` (`sharedGridsExt`) cleanly separated if desired by downstream integrators. -/
theorem finite_slab_4e18_to_1e1600_of_two_covers
    (hSound922 : ∀ ch ∈ allChunks, ∀ c ∈ ch.certs,
      checkCellCert sharedGrids sharedHeads ch.dpTab ch.envTab ch.qrTab c = true →
      0 < c.netMarginLo →
      ∀ N : ℕ, Even N →
        (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ) →
        Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ) →
        ∃ p m : ℕ, p.Prime ∧ 0 < m ∧ N = p + m ∧ Ω m ≤ 2)
    (hSoundExt : ∀ ch ∈ extChunks, ∀ c ∈ ch.certs,
      checkCellCert sharedGridsExt sharedHeads ch.dpTab ch.envTab ch.qrTab c = true →
      0 < c.netMarginLo →
      ∀ N : ℕ, Even N →
        (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ) →
        Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ) →
        ∃ p m : ℕ, p.Prime ∧ 0 < m ∧ N = p + m ∧ Ω m ≤ 2) :
    ∀ N : ℕ, 4 * 10 ^ 18 ≤ N → N ≤ 10 ^ 1600 → Even N →
      ∃ p m : ℕ, p.Prime ∧ 0 < m ∧ N = p + m ∧ Ω m ≤ 2 := by
  intro N hlo hhi hEven
  have hL : ((4283 : ℕ) : ℝ) / ((100 : ℕ) : ℝ) ≤ Real.log (N : ℝ) := by
    simpa only [Nat.cast_ofNat] using log_ge_42p83_of_ge_4e18 hlo
  have hR : Real.log (N : ℝ) ≤ ((3685 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) := by
    simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using log_le_3685_of_le_1e1600 hhi
  rcases le_or_gt (Real.log (N : ℝ)) (((922 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) with hMid | hMid
  · exact finite_cover_sound_of_cell_sound sharedGrids sharedHeads 4283 100 922 1
      (by decide) (by decide) allChunks coverFrom01 hSound922 N hEven hL hMid
  · exact finite_cover_sound_of_cell_sound sharedGridsExt sharedHeads 922 1 3685 1
      (by decide) (by decide) extChunks cover_922_to_3685_valid hSoundExt N hEven hMid.le hR

/-- Preserved `[4 * 10^18, 10^400]` bridge using `CoverAll.coverFrom01` + `log_le_922_of_le_1e400`. -/
theorem finite_slab_4e18_to_1e400_of_cell_sound
    (hCellSound : ∀ ch ∈ allChunks, ∀ c ∈ ch.certs,
      checkCellCert sharedGrids sharedHeads ch.dpTab ch.envTab ch.qrTab c = true →
      0 < c.netMarginLo →
      ∀ N : ℕ, Even N →
        (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ) →
        Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ) →
        ∃ p m : ℕ, p.Prime ∧ 0 < m ∧ N = p + m ∧ Ω m ≤ 2) :
    ∀ N : ℕ, 4 * 10 ^ 18 ≤ N → N ≤ 10 ^ 400 → Even N →
      ∃ p m : ℕ, p.Prime ∧ 0 < m ∧ N = p + m ∧ Ω m ≤ 2 := by
  intro N hlo hhi hEven
  have hL : ((4283 : ℕ) : ℝ) / ((100 : ℕ) : ℝ) ≤ Real.log (N : ℝ) := by
    simpa only [Nat.cast_ofNat] using log_ge_42p83_of_ge_4e18 hlo
  have hR : Real.log (N : ℝ) ≤ ((922 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) := by
    simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using log_le_922_of_le_1e400_uncond hhi
  exact finite_cover_sound_of_cell_sound sharedGrids sharedHeads 4283 100 922 1
    (by decide) (by decide) allChunks coverFrom01 hCellSound N hEven hL hR

end BuchstabSwitchingK2.FiniteSlabs
