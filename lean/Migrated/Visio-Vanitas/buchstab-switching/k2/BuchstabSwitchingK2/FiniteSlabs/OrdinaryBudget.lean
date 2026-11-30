import BuchstabSwitchingK2.FiniteSlabs.CertTypes
import BuchstabSwitchingK2.FiniteSlabs.GridInterval
import BuchstabSwitchingK2.FiniteSlabs.OddStoppingTree
import BuchstabSwitchingK2.FiniteSlabs.RosserBinDP
import BuchstabSwitchingK2.FiniteSlabs.FoldedHead
import BuchstabSwitchingK2.Core.MultiplicativeOmega
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Finite Slab Ordinary Sieve Budget & Chen `1 + 2` Score Soundness (`OrdinaryBudget.lean`)

Formalizes the complete ordinary-side Chen `1 + 2` sieve budget for both smoothing weight modes
(`WeightMode.quad` $w(x) = x(1-x)$ and `WeightMode.linear` $w(x) = 1 - x$) across the finite
slab bridge $[4 \cdot 10^{18}, 10^{1600}]$ (`[42.83, 3685]`) in pure `Lean v4.36.0`:

1. **Chen Pointwise Weighted Score Identity** (`chen_pointwise_weighted_ineq`,
   `chen_pointwise_weighted_strict_ineq`):
   For any `1 ≤ Z ≤ Y` with `N < Z * Y^3`, every `n = N - p` surviving `P_N(Z)` with `Ω(n) ≥ 3`
   is killed either by a square prime factor `q^2 ∣ n` (`q > Z`), by `≥ 2` medium prime factors
   `q ∈ (Z, Y]`, or by a switched triple (`1`-medium with weight `1/2`, or `0`-medium with weight `1`),
   yielding `ordinaryScore - switchedTripleSum ≤ weightedChenCount`.
2. **Exact Elementary Bin Partition, Unimodal Odd-Multiple Square Tail & Endpoint Discrepancy**:
   - Exact logarithmic bin partition (`sum_mediumPrimes_eq_sum_bins`, `sum_largePrimes_eq_sum_bins_add_tail`);
   - Exact closed-form unimodal odd-multiple Riemann-sum bound (`sum_odd_multiples_modeWeight_le`)
     giving `∑_{k odd, k q^2 < N} w(1 - k q^2 / N) ≤ X / (2 q^2) + M` for BOTH `.quad` and `.linear`;
   - Unconditional Von Mangoldt vs prime-shift + boundary discrepancy bound (`endpoint_discrepancy_le`).
3. **Exact Divisor-Sum Sieve Bridges to `RosserBinDP`, `OddStoppingTree` (Rigor Fix #1), and
   `FoldedHead` (Rigor Fix #2)**:
   - `rosserDivisorSum_eval_eq_rosserWeight`, `rosserDivisorSum_totient_eq_expectedGap`,
     `rosserExpectedGap_deletion_eq_filter`, `rosserSupportCount_filter_le`;
   - `treeDivisorSum_eval_eq_evalTree`, `treeDivisorSum_mult_eq_normalizedTreeGap`, applying
     `OddStoppingTree.indicator_le_evalTree`, `OddStoppingTree.abs_evalTree_le_treeExactMaxWeight`
     (**Rigor Fix #1**), and `OddStoppingTree.normalizedTreeGap_mono`;
   - `iterate_fullConductorSum_deletions`, `folded_phi_star_deletion_contraction` (**Rigor Fix #2**),
     and `folded_conductor_div_VN_le`.
4. **Certified Ordinary Budget Soundness (`ordinary_cert_sound`, `ordinary_cert_sound_strict`,
   `cell_chen_1p2_of_ordinary_and_switched`)**:
   Parametrized cleanly over explicit `ProgressionBoundHyp` (matching `OrdinaryProgression.lean`)
   and `PrimeGridHyp` (matching `PrimeGridSoundness.lean`), proving that whenever
   `checkCellCert` succeeds on `c : FiniteCellCert` and `Even N` satisfies
   `c.aNum / c.aDen ≤ Real.log N ≤ c.bNum / c.bDen`, the certified `ordinaryLo / SCALE * (X * V_N(z))`
   lower-bounds the ordinary Chen score minus non-triple survivors.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open scoped BigOperators Classical

noncomputable section

/-! ## Section 1: Outward `SciHi`, `GridI` & `ceilDiv` Soundness Helpers (`SCALE = 10^10`) -/

private theorem ten_pos_ob : (0 : ℝ) < 10 := by norm_num
private theorem ten_ne_ob : (10 : ℝ) ≠ 0 := by norm_num

private theorem ceilDiv_nonneg_ob {m d : ℤ} (hm : 0 ≤ m) (hd : 0 < d) : 0 ≤ ceilDiv m d := by
  have h := self_le_ceilDiv_mul m hd
  nlinarith

private theorem ceilDiv_ten_step_ob (m e : ℤ) :
    (m : ℝ) * (10 : ℝ) ^ e ≤ (ceilDiv m 10 : ℝ) * (10 : ℝ) ^ (e + 1) := by
  have hm : (m : ℝ) ≤ (ceilDiv m 10 : ℝ) * 10 := by
    exact_mod_cast self_le_ceilDiv_mul m (by norm_num : (0 : ℤ) < 10)
  have hpow : (0 : ℝ) < (10 : ℝ) ^ e := zpow_pos ten_pos_ob e
  calc
    (m : ℝ) * (10 : ℝ) ^ e ≤ ((ceilDiv m 10 : ℝ) * 10) * (10 : ℝ) ^ e :=
      mul_le_mul_of_nonneg_right hm hpow.le
    _ = (ceilDiv m 10 : ℝ) * ((10 : ℝ) ^ e * (10 : ℝ) ^ (1 : ℤ)) := by rw [zpow_one]; ring
    _ = (ceilDiv m 10 : ℝ) * (10 : ℝ) ^ (e + 1) := by rw [← zpow_add₀ ten_ne_ob e 1]

private theorem sciHi_ofScaled12_mem {x : ℝ} {xHi : ℤ}
    (hx0 : 0 ≤ x) (hx : x ≤ (xHi : ℝ) / (SCALE : ℝ)) :
    SciHi.MemUpper x (SciHi.ofScaled12 xHi) := by
  unfold SciHi.ofScaled12
  simp only [bleInt_eq]
  by_cases hle : xHi ≤ 0
  · simp only [hle, decide_true, ↓reduceIte]
    have hdiv : (xHi : ℝ) / (SCALE : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hle) SCALE_real_pos.le
    have hxeq : x = 0 := le_antisymm (hx.trans hdiv) hx0
    simp [SciHi.MemUpper, SciHi.val, hxeq]
  · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
    apply SciHi.normPos_mem hx0 xHi (-10)
    have hS10 : (SCALE : ℝ) = (10 : ℝ) ^ (10 : ℤ) := by rw [SCALE_eq_pow]; norm_num
    rw [zpow_neg, ← div_eq_mul_inv, ← hS10]
    exact hx

private theorem sciHi_ofNat_mem (n : ℕ) : SciHi.MemUpper (n : ℝ) (SciHi.ofNat n) := by
  unfold SciHi.ofNat
  by_cases hn : n = 0
  · subst hn; simp [SciHi.MemUpper, SciHi.val]
  · simp only [beq_iff_eq, hn, ↓reduceIte]
    apply SciHi.normPos_mem (Nat.cast_nonneg n) (n : ℤ) 0
    simp

private theorem sciHi_addOrdered_mem {am ae bm be : ℤ} (ha : 0 ≤ am) (hb : 0 ≤ bm) (he : be ≤ ae) :
    SciHi.MemUpper ((am : ℝ) * (10 : ℝ) ^ ae + (bm : ℝ) * (10 : ℝ) ^ be)
      (SciHi.addOrdered am ae bm be) := by
  unfold SciHi.addOrdered
  dsimp only
  set diff : ℕ := (ae - be).toNat
  have hdiff_eq : (diff : ℤ) = ae - be := Int.toNat_of_nonneg (by lia)
  have hae_eq : ae = be + (diff : ℤ) := by lia
  have hpow_pos : (0 : ℝ) < (10 : ℝ) ^ be := zpow_pos ten_pos_ob be
  have h10d_pos : (0 : ℤ) < (10 : ℤ) ^ diff := pow_pos (by norm_num) diff
  have h10d_R : (((10 : ℤ) ^ diff : ℤ) : ℝ) = (10 : ℝ) ^ (diff : ℤ) := by
    rw [zpow_natCast]; push_cast; rfl
  have h10d_ne : ((10 : ℝ) ^ diff) ≠ 0 := (pow_pos ten_pos_ob diff).ne'
  have hsum_eq : (am : ℝ) * (10 : ℝ) ^ ae + (bm : ℝ) * (10 : ℝ) ^ be =
      ((am * (10 : ℤ) ^ diff + bm : ℤ) : ℝ) / ((10 : ℤ) ^ diff : ℝ) * (10 : ℝ) ^ ae := by
    rw [hae_eq, zpow_add₀ ten_ne_ob, zpow_natCast]
    push_cast
    field_simp [h10d_ne]
  have hbranch_exact :
      SciHi.MemUpper ((am : ℝ) * (10 : ℝ) ^ ae + (bm : ℝ) * (10 : ℝ) ^ be)
        (let p10 : ℤ := Int.ofNat (10 ^ diff)
         let m := ceilDiv (am * p10 + bm) p10
         if bleInt SCI_HI m then ⟨ceilDiv m 10, ae + 1⟩ else ⟨m, ae⟩) := by
    dsimp only
    simp only [bleInt_eq, Int.ofNat_eq_natCast, Int.natCast_pow, Nat.cast_ofNat]
    let p10 : ℤ := (10 : ℤ) ^ diff
    let m : ℤ := ceilDiv (am * p10 + bm) p10
    have hm_nn : 0 ≤ m := ceilDiv_nonneg_ob (add_nonneg (mul_nonneg ha h10d_pos.le) hb) h10d_pos
    have hcd := le_ceilDiv_real (am * p10 + bm) h10d_pos
    have hcd' : ((am * (10 : ℤ) ^ diff + bm : ℤ) : ℝ) / ((10 : ℤ) ^ diff : ℝ) ≤ (m : ℝ) := by
      dsimp only [p10, m] at hcd ⊢
      simpa [Int.cast_pow] using hcd
    have hle : (am : ℝ) * (10 : ℝ) ^ ae + (bm : ℝ) * (10 : ℝ) ^ be ≤ (m : ℝ) * (10 : ℝ) ^ ae := by
      rw [hsum_eq]
      exact mul_le_mul_of_nonneg_right hcd' (zpow_pos ten_pos_ob ae).le
    split_ifs with hhi
    · refine ⟨ceilDiv_nonneg_ob hm_nn (by norm_num), ?_⟩
      dsimp only [SciHi.val]
      exact hle.trans (ceilDiv_ten_step_ob m ae)
    · exact ⟨hm_nn, hle⟩
  by_cases h13 : Nat.ble 13 diff = true
  · simp only [h13, ↓reduceIte]
    by_cases hbm : bleInt bm 10000000000000 = true
    · simp only [hbm, ↓reduceIte]
      have hdiff13 : 13 ≤ diff := Nat.ble_eq.mp h13
      have hbm13 : bm ≤ (10 : ℤ) ^ 13 := by
        rw [bleInt_eq, decide_eq_true_eq] at hbm
        exact hbm
      have hbm_le_p10 : (bm : ℝ) ≤ (10 : ℝ) ^ (diff : ℤ) := by
        have h1 : (bm : ℝ) ≤ (10 : ℝ) ^ (13 : ℕ) := by exact_mod_cast hbm13
        have h2 : (10 : ℝ) ^ (13 : ℕ) ≤ (10 : ℝ) ^ diff := pow_le_pow_right₀ (by norm_num) hdiff13
        rw [zpow_natCast]; exact h1.trans h2
      have hsmall : (bm : ℝ) * (10 : ℝ) ^ be ≤ (10 : ℝ) ^ ae := by
        rw [hae_eq, zpow_add₀ ten_ne_ob, mul_comm ((10 : ℝ) ^ be)]
        exact mul_le_mul_of_nonneg_right hbm_le_p10 hpow_pos.le
      have hle : (am : ℝ) * (10 : ℝ) ^ ae + (bm : ℝ) * (10 : ℝ) ^ be ≤
          ((am + 1 : ℤ) : ℝ) * (10 : ℝ) ^ ae := by
        push_cast; linarith
      have hm_nn : 0 ≤ am + 1 := by lia
      split_ifs with hhi
      · refine ⟨ceilDiv_nonneg_ob hm_nn (by norm_num), ?_⟩
        dsimp only [SciHi.val]
        exact hle.trans (ceilDiv_ten_step_ob (am + 1) ae)
      · exact ⟨hm_nn, hle⟩
    · simp only [hbm, Bool.false_eq_true, ↓reduceIte]
      exact hbranch_exact
  · simp only [h13, Bool.false_eq_true, ↓reduceIte]
    exact hbranch_exact

private theorem sciHi_add_mem {x y : ℝ} {a b : SciHi} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hx : SciHi.MemUpper x a) (hy : SciHi.MemUpper y b) :
    SciHi.MemUpper (x + y) (a.add b) := by
  unfold SciHi.add
  simp only [bleInt_eq, bltInt_eq]
  by_cases ha0 : a.mant ≤ 0
  · simp only [ha0, decide_true, ↓reduceIte]
    have ham : a.mant = 0 := le_antisymm ha0 hx.1
    have hx_eq : x = 0 := le_antisymm (by simpa [SciHi.val, ham] using hx.2) hx0
    simpa [hx_eq] using hy
  · simp only [ha0, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hb0 : b.mant ≤ 0
    · simp only [hb0, decide_true, ↓reduceIte]
      have hbm : b.mant = 0 := le_antisymm hb0 hy.1
      have hy_eq : y = 0 := le_antisymm (by simpa [SciHi.val, hbm] using hy.2) hy0
      simpa [hy_eq] using hx
    · simp only [hb0, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : a.exp10 < b.exp10
      · simp only [hlt, decide_true, ↓reduceIte]
        have hm := sciHi_addOrdered_mem hy.1 hx.1 hlt.le
        have hsum : x + y ≤ (b.mant : ℝ) * (10 : ℝ) ^ b.exp10 + (a.mant : ℝ) * (10 : ℝ) ^ a.exp10 := by
          unfold SciHi.MemUpper SciHi.val at hx hy
          linarith [hx.2, hy.2]
        exact ⟨hm.1, hsum.trans hm.2⟩
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hm := sciHi_addOrdered_mem hx.1 hy.1 (le_of_not_gt hlt)
        exact ⟨hm.1, (add_le_add hx.2 hy.2).trans hm.2⟩

private theorem mul_one_add_le_ceilDiv_scale {m g : ℝ} {mHi gHi : ℤ}
    (_hm0 : 0 ≤ m) (hg0 : 0 ≤ 1 + g) (hmHi : 0 ≤ mHi)
    (hm : m ≤ (mHi : ℝ) / (SCALE : ℝ)) (hg : g ≤ (gHi : ℝ) / (SCALE : ℝ)) :
    m * (1 + g) ≤ (ceilDiv (mHi * (SCALE + gHi)) SCALE : ℝ) / (SCALE : ℝ) := by
  have hS := SCALE_real_pos
  have h1g : 1 + g ≤ ((SCALE + gHi : ℤ) : ℝ) / (SCALE : ℝ) := by
    push_cast
    rw [add_div, div_self hS.ne']
    linarith
  have hmul : m * (1 + g) ≤
      ((mHi : ℝ) / (SCALE : ℝ)) * (((SCALE + gHi : ℤ) : ℝ) / (SCALE : ℝ)) :=
    mul_le_mul hm h1g hg0 (div_nonneg (by exact_mod_cast hmHi) hS.le)
  have hcd := le_ceilDiv_real (mHi * (SCALE + gHi)) SCALE_pos
  push_cast at hcd
  have hstep :
      ((mHi : ℝ) / (SCALE : ℝ)) * (((SCALE + gHi : ℤ) : ℝ) / (SCALE : ℝ)) ≤
        (ceilDiv (mHi * (SCALE + gHi)) SCALE : ℝ) / (SCALE : ℝ) := by
    rw [div_mul_div_comm, ← div_div]
    push_cast
    exact div_le_div_of_nonneg_right hcd hS.le
  exact hmul.trans hstep

private theorem half_le_ceilDiv_two_scale {x : ℝ} {s : ℤ}
    (hx : x ≤ (s : ℝ) / (SCALE : ℝ)) :
    (1 / 2 : ℝ) * x ≤ (ceilDiv s 2 : ℝ) / (SCALE : ℝ) := by
  have hS := SCALE_real_pos
  have hcd : (s : ℝ) / 2 ≤ (ceilDiv s 2 : ℝ) := by
    simpa using le_ceilDiv_real s (by norm_num : (0 : ℤ) < 2)
  calc
    (1 / 2 : ℝ) * x ≤ (1 / 2 : ℝ) * ((s : ℝ) / (SCALE : ℝ)) := by linarith
    _ = ((s : ℝ) / 2) / (SCALE : ℝ) := by ring
    _ ≤ (ceilDiv s 2 : ℝ) / (SCALE : ℝ) := div_le_div_of_nonneg_right hcd hS.le

/-- Outward soundness of `CertTypes.linearOrdCoeffHi`: encloses
    `max(3127/500, (43/80) * (k / stepInv)) + (bNum / bDen) / 800`. -/
theorem linearOrdCoeff_le_linearOrdCoeffHi {bNum bDen k stepInv : ℕ}
    (hbDen : 0 < bDen) (hsi : 0 < stepInv) :
    max (3127 / 500 : ℝ) ((43 / 80 : ℝ) * ((k : ℝ) / (stepInv : ℝ))) +
      ((bNum : ℝ) / (bDen : ℝ)) / 800 ≤
      (linearOrdCoeffHi bNum bDen k stepInv : ℝ) / (SCALE : ℝ) := by
  unfold linearOrdCoeffHi
  dsimp only
  have hbDenR : (0 : ℝ) < (bDen : ℝ) := Nat.cast_pos.mpr hbDen
  have hsiR : (0 : ℝ) < (stepInv : ℝ) := Nat.cast_pos.mpr hsi
  by_cases hcmp : 3127 * 80 * stepInv ≥ 43 * k * 500
  · simp only [hcmp, ↓reduceIte]
    have hden_pos : 0 < 500 * 800 * bDen := by positivity
    have hmem := (GridI.ofRatParts_mem ((3127 * (800 * bDen) + bNum * 500 : ℕ) : ℤ) hden_pos).2
    have hcmpR : (43 / 80 : ℝ) * ((k : ℝ) / (stepInv : ℝ)) ≤ 3127 / 500 := by
      have hnat : ((43 * k * 500 : ℕ) : ℝ) ≤ ((3127 * 80 * stepInv : ℕ) : ℝ) := by
        exact_mod_cast hcmp
      push_cast at hnat
      rw [show (43 / 80 : ℝ) * ((k : ℝ) / (stepInv : ℝ)) = (43 * (k : ℝ)) / (80 * (stepInv : ℝ)) by ring,
        div_le_iff₀ (by positivity : (0 : ℝ) < 80 * (stepInv : ℝ))]
      linarith
    rw [max_eq_left hcmpR]
    have heq : (3127 / 500 : ℝ) + ((bNum : ℝ) / (bDen : ℝ)) / 800 =
        ((((3127 * (800 * bDen) + bNum * 500 : ℕ) : ℤ) : ℝ) / ((500 * 800 * bDen : ℕ) : ℝ)) := by
      push_cast
      field_simp [hbDenR.ne']
      ring
    rw [heq]
    exact hmem
  · simp only [hcmp, ↓reduceIte]
    have hden_pos : 0 < 80 * stepInv * 800 * bDen := by positivity
    have hmem := (GridI.ofRatParts_mem
      ((43 * k * (800 * bDen) + bNum * (80 * stepInv) : ℕ) : ℤ) hden_pos).2
    have hcmpR : (3127 / 500 : ℝ) ≤ (43 / 80 : ℝ) * ((k : ℝ) / (stepInv : ℝ)) := by
      have hnat : ((3127 * 80 * stepInv : ℕ) : ℝ) ≤ ((43 * k * 500 : ℕ) : ℝ) := by
        exact_mod_cast (le_of_not_ge hcmp)
      push_cast at hnat
      rw [show (43 / 80 : ℝ) * ((k : ℝ) / (stepInv : ℝ)) = (43 * (k : ℝ)) / (80 * (stepInv : ℝ)) by ring,
        le_div_iff₀ (by positivity : (0 : ℝ) < 80 * (stepInv : ℝ))]
      linarith
    rw [max_eq_right hcmpR]
    have heq : (43 / 80 : ℝ) * ((k : ℝ) / (stepInv : ℝ)) + ((bNum : ℝ) / (bDen : ℝ)) / 800 =
        ((((43 * k * (800 * bDen) + bNum * (80 * stepInv) : ℕ) : ℤ) : ℝ) /
          ((80 * stepInv * 800 * bDen : ℕ) : ℝ)) := by
      push_cast
      field_simp [hbDenR.ne', hsiR.ne']
    rw [heq]
    exact hmem

/-- Exact slope constant `50/193` (`.quad`) or `43/80` (`.linear`). -/
def modeLogSlope (mode : WeightMode) : ℝ :=
  match mode with
  | .quad => 50 / 193
  | .linear => 43 / 80

/-- Exact per-bin degree slope `modeLogSlope mode / stepInv`. -/
def modeDegSlope (mode : WeightMode) (stepInv : ℕ) : ℝ :=
  modeLogSlope mode / (stepInv : ℝ)

private theorem degSlope_mem (mode : WeightMode) {stepInv : ℕ} (hsi : 0 < stepInv) :
    SciHi.MemUpper (modeDegSlope mode stepInv)
      (match mode with
       | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 (193 * stepInv)).hi
       | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 (80 * stepInv)).hi) := by
  have hsiR : (0 : ℝ) < (stepInv : ℝ) := Nat.cast_pos.mpr hsi
  cases mode with
  | quad =>
    apply sciHi_ofScaled12_mem (by unfold modeDegSlope modeLogSlope; positivity)
    have hm := (GridI.ofRatParts_mem 50 (by positivity : 0 < 193 * stepInv)).2
    have heq : modeDegSlope .quad stepInv = ((50 : ℤ) : ℝ) / ((193 * stepInv : ℕ) : ℝ) := by
      unfold modeDegSlope modeLogSlope; push_cast; field_simp [hsiR.ne']
    rw [heq]; exact hm
  | linear =>
    apply sciHi_ofScaled12_mem (by unfold modeDegSlope modeLogSlope; positivity)
    have hm := (GridI.ofRatParts_mem 43 (by positivity : 0 < 80 * stepInv)).2
    have heq : modeDegSlope .linear stepInv = ((43 : ℤ) : ℝ) / ((80 * stepInv : ℕ) : ℝ) := by
      unfold modeDegSlope modeLogSlope; push_cast; field_simp [hsiR.ne']
    rw [heq]; exact hm

private theorem logSlope_mem (mode : WeightMode) :
    SciHi.MemUpper (modeLogSlope mode)
      (match mode with
       | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 193).hi
       | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 80).hi) := by
  cases mode with
  | quad =>
    apply sciHi_ofScaled12_mem (by unfold modeLogSlope; positivity)
    simpa [modeLogSlope] using (GridI.ofRatParts_mem 50 (by norm_num : 0 < 193)).2
  | linear =>
    apply sciHi_ofScaled12_mem (by unfold modeLogSlope; positivity)
    simpa [modeLogSlope] using (GridI.ofRatParts_mem 43 (by norm_num : 0 < 80)).2

/-! ## Section 2: Smoothed Weight Kernels & Chen `1 + 2` Pointwise Weighted Score Identity -/

/-- Normalized smoothing weight kernel on `[0, 1]`:
    - `.quad`: `w(u) = u * (1 - u)` (`∫₀¹ w = 1/6`, `max = 1/4`)
    - `.linear`: `w(u) = 1 - u` (`∫₀¹ w = 1/2`, `max = 1`). -/
def modeWeight (mode : WeightMode) (u : ℝ) : ℝ :=
  match mode with
  | .quad => u * (1 - u)
  | .linear => 1 - u

/-- Normalization constant `c_mode`: `6` for `.quad`, `2` for `.linear`. -/
def modeNormConst (mode : WeightMode) : ℝ :=
  match mode with
  | .quad => 6
  | .linear => 2

/-- Maximum weight `M_mode = sup_{u ∈ [0, 1]} w(u)`: `1/4` for `.quad`, `1` for `.linear`. -/
def modeWeightMax (mode : WeightMode) : ℝ :=
  match mode with
  | .quad => 1 / 4
  | .linear => 1

/-- Main-term volume `X(mode, N) = N / modeNormConst mode` (`N / 6` for `.quad`, `N / 2` for `.linear`). -/
def modeVolumeX (mode : WeightMode) (N : ℝ) : ℝ :=
  N / modeNormConst mode

theorem modeNormConst_pos (mode : WeightMode) : 0 < modeNormConst mode := by
  cases mode <;> simp [modeNormConst]

theorem modeWeightMax_pos (mode : WeightMode) : 0 < modeWeightMax mode := by
  cases mode <;> simp [modeWeightMax]

theorem modeVolumeX_pos (mode : WeightMode) {N : ℝ} (hN : 0 < N) : 0 < modeVolumeX mode N :=
  div_pos hN (modeNormConst_pos mode)

theorem modeWeight_nonneg (mode : WeightMode) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ modeWeight mode u := by
  cases mode with
  | quad => exact mul_nonneg hu0 (by linarith)
  | linear => dsimp [modeWeight]; linarith

theorem modeWeight_le_max (mode : WeightMode) {u : ℝ} (hu0 : 0 ≤ u) (_hu1 : u ≤ 1) :
    modeWeight mode u ≤ modeWeightMax mode := by
  cases mode with
  | quad =>
    dsimp [modeWeight, modeWeightMax]
    nlinarith [sq_nonneg (u - 1 / 2)]
  | linear =>
    dsimp [modeWeight, modeWeightMax]
    linarith

/-- Prime-shift weight `log p * w_mode(p / N)` for `p < N`. -/
def primeShiftWeight (mode : WeightMode) (N p : ℕ) : ℝ :=
  Real.log (p : ℝ) * modeWeight mode ((p : ℝ) / (N : ℝ))

/-- Von Mangoldt weight `Λ(n) * w_mode(n / N)` for `n < N`. -/
def vonMangoldtWeight (mode : WeightMode) (N n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n * modeWeight mode ((n : ℝ) / (N : ℝ))

theorem primeShiftWeight_nonneg (mode : WeightMode) {N p : ℕ} (hp1 : 1 ≤ p) (hpN : p ≤ N) :
    0 ≤ primeShiftWeight mode N p := by
  unfold primeShiftWeight
  apply mul_nonneg (Real.log_nonneg (by exact_mod_cast hp1))
  by_cases hN0 : N = 0
  · subst hN0
    have : p = 0 := Nat.eq_zero_of_le_zero hpN
    lia
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
    exact modeWeight_nonneg mode (div_nonneg (Nat.cast_nonneg p) hNpos.le)
      ((div_le_one hNpos).mpr (by exact_mod_cast hpN))

theorem primeShiftWeight_le_max_log (mode : WeightMode) {N p : ℕ} (hp1 : 1 ≤ p) (hpN : p ≤ N) :
    primeShiftWeight mode N p ≤ modeWeightMax mode * Real.log (N : ℝ) := by
  have hNpos : 0 < N := lt_of_lt_of_le (by lia : 0 < p) hpN
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
  have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hpR
  have hlog_le : Real.log (p : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by linarith) (by exact_mod_cast hpN)
  have hw_le : modeWeight mode ((p : ℝ) / (N : ℝ)) ≤ modeWeightMax mode :=
    modeWeight_le_max mode (div_nonneg (Nat.cast_nonneg p) hNR.le)
      ((div_le_one hNR).mpr (by exact_mod_cast hpN))
  unfold primeShiftWeight
  calc
    Real.log (p : ℝ) * modeWeight mode ((p : ℝ) / (N : ℝ))
        ≤ Real.log (p : ℝ) * modeWeightMax mode := mul_le_mul_of_nonneg_left hw_le hlog_nn
    _ = modeWeightMax mode * Real.log (p : ℝ) := mul_comm _ _
    _ ≤ modeWeightMax mode * Real.log (N : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_le (modeWeightMax_pos mode).le

theorem vonMangoldtWeight_nonneg (mode : WeightMode) {N n : ℕ} (hnN : n ≤ N) :
    0 ≤ vonMangoldtWeight mode N n := by
  unfold vonMangoldtWeight
  by_cases hN0 : N = 0
  · subst hN0
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero hnN
    simp [hn0]
  · have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
    exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (modeWeight_nonneg mode (div_nonneg (Nat.cast_nonneg n) hNR.le)
        ((div_le_one hNR).mpr (by exact_mod_cast hnN)))

theorem vonMangoldtWeight_eq_primeShiftWeight (mode : WeightMode) {N p : ℕ} (hp : p.Prime) :
    vonMangoldtWeight mode N p = primeShiftWeight mode N p := by
  unfold vonMangoldtWeight primeShiftWeight
  rw [ArithmeticFunction.vonMangoldt_apply_prime hp]

/-- Exact weighted Chen `1 + 2` representation sum over primes `p < N` with `0 < N - p`
    and `Ω(N - p) ≤ 2`. -/
def weightedChenCount (mode : WeightMode) (N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range N).filter (fun p => p.Prime ∧ 0 < N - p ∧ omegaMult (N - p) ≤ 2),
    primeShiftWeight mode N p

/-- Strict weighted Chen `1 + 2` representation sum over primes `p < N` with `2 ≤ N - p`
    and `Ω(N - p) ≤ 2` (so `N - p` is genuinely a prime or a semiprime). -/
def weightedChenCountStrict (mode : WeightMode) (N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range N).filter (fun p => p.Prime ∧ 2 ≤ N - p ∧ omegaMult (N - p) ≤ 2),
    primeShiftWeight mode N p

theorem weightedChenCountStrict_le_weightedChenCount (mode : WeightMode) (N : ℕ) :
    weightedChenCountStrict mode N ≤ weightedChenCount mode N := by
  unfold weightedChenCountStrict weightedChenCount
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
    exact ⟨hp.1, hp.2.1, by lia, hp.2.2.2⟩
  · intro p hp _
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    exact primeShiftWeight_nonneg mode hp.2.1.one_le hp.1.le

/-- Shifted primes `p < N` coprime to `N` whose shift `N - p` avoids all primes `≤ Z`. -/
def sievedPrimesReal (N : ℕ) (Z : ℝ) : Finset ℕ :=
  (Finset.range N).filter fun p =>
    p.Prime ∧ ¬ p ∣ N ∧ ∀ r : ℕ, r.Prime → (r : ℝ) ≤ Z → ¬ r ∣ N - p

/-- Medium primes `q < N` coprime to `N` with `Z < q ≤ Y`. -/
def mediumPrimesReal (N : ℕ) (Z Y : ℝ) : Finset ℕ :=
  (Finset.range N).filter fun q =>
    q.Prime ∧ ¬ q ∣ N ∧ Z < (q : ℝ) ∧ (q : ℝ) ≤ Y

/-- Large primes `q < N` coprime to `N` with `Z < q`. -/
def largePrimesReal (N : ℕ) (Z : ℝ) : Finset ℕ :=
  (Finset.range N).filter fun q =>
    q.Prime ∧ ¬ q ∣ N ∧ Z < (q : ℝ)

/-- Switched `1`-medium prime triple: `n = q * r * s` with `Z < q ≤ Y < r < s`. -/
def oneMediumTriple (Z Y : ℝ) (n : ℕ) : Prop :=
  ∃ q r s : ℕ, q.Prime ∧ r.Prime ∧ s.Prime ∧
    Z < (q : ℝ) ∧ (q : ℝ) ≤ Y ∧ Y < (r : ℝ) ∧ r < s ∧ n = q * r * s

/-- Switched `0`-medium prime triple: `n = q * r * s` with `Y < q < r < s`. -/
def zeroMediumTriple (Y : ℝ) (n : ℕ) : Prop :=
  ∃ q r s : ℕ, q.Prime ∧ r.Prime ∧ s.Prime ∧
    Y < (q : ℝ) ∧ q < r ∧ r < s ∧ n = q * r * s

/-- Ordinary Chen score: `S_1(Z) - (1/2) * ∑_{Z < q ≤ Y} S_1(Z; q) - ∑_{q > Z} S_1(Z; q^2)`. -/
def ordinaryScore (mode : WeightMode) (N : ℕ) (Z Y : ℝ) : ℝ :=
  (∑ p ∈ sievedPrimesReal N Z, primeShiftWeight mode N p) -
  (1 / 2 : ℝ) * ∑ q ∈ mediumPrimesReal N Z Y,
    ∑ p ∈ (sievedPrimesReal N Z).filter (fun p => q ∣ N - p), primeShiftWeight mode N p -
  ∑ q ∈ largePrimesReal N Z,
    ∑ p ∈ (sievedPrimesReal N Z).filter (fun p => q ^ 2 ∣ N - p), primeShiftWeight mode N p

/-- Switched triple sum: `(1/2) * (1-medium triples) + (0-medium triples)`. -/
def switchedTripleSum (mode : WeightMode) (N : ℕ) (Z Y : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ p ∈ (sievedPrimesReal N Z).filter (fun p => oneMediumTriple Z Y (N - p)),
    primeShiftWeight mode N p +
  ∑ p ∈ (sievedPrimesReal N Z).filter (fun p => zeroMediumTriple Y (N - p)),
    primeShiftWeight mode N p

private theorem not_dvd_of_dvd_sub_ob {N p r : ℕ} (hpN : p < N) (hp_prime : p.Prime)
    (hp_ndvd : ¬ p ∣ N) (hr_prime : r.Prime) (hr_sub : r ∣ N - p) :
    ¬ r ∣ N := by
  intro hrN
  have hrp : r ∣ p := by
    have h1 : N - (N - p) = p := Nat.sub_sub_self hpN.le
    rw [← h1]
    exact Nat.dvd_sub hrN hr_sub
  have heq : r = p := (Nat.prime_dvd_prime_iff_eq hr_prime hp_prime).mp hrp
  subst heq
  exact hp_ndvd hrN

private theorem sublist_prod_dvd : ∀ {L₁ L₂ : List ℕ}, List.Sublist L₁ L₂ → L₁.prod ∣ L₂.prod
  | _, _, .slnil => dvd_refl 1
  | _, _, .cons a h => dvd_trans (sublist_prod_dvd h) (dvd_mul_left _ a)
  | _, _, .cons_cons a h => mul_dvd_mul_left a (sublist_prod_dvd h)

private theorem nodup_primeFactorsList_of_no_sq {n : ℕ} (hn : 0 < n)
    (hnosq : ∀ q : ℕ, q.Prime → ¬ q ^ 2 ∣ n) :
    n.primeFactorsList.Nodup := by
  rw [List.nodup_iff_count_le_one]
  intro q
  by_cases hq : q.Prime
  · by_contra hgt
    have h2 : 2 ≤ n.primeFactorsList.count q := by lia
    have hsub : List.Sublist (List.replicate 2 q) n.primeFactorsList :=
      List.replicate_sublist_iff.mpr h2
    have hdvd : q ^ 2 ∣ n := by
      have h1 := sublist_prod_dvd hsub
      rw [List.prod_replicate, Nat.prod_primeFactorsList hn.ne'] at h1
      exact h1
    exact hnosq q hq hdvd
  · have hnot : q ∉ n.primeFactorsList := fun hmem => hq (Nat.prime_of_mem_primeFactorsList hmem)
    rw [List.count_eq_zero.mpr hnot]
    exact Nat.zero_le 1

/-- **Pointwise Chen `1 + 2` Score Inequality**:
    For every `p ∈ sievedPrimesReal N Z` when `1 ≤ Z ≤ Y` and `N < Z * Y^3`,
    `1 - (1/2) * #{q ∈ (Z, Y] : q ∣ N-p} - #{q > Z : q^2 ∣ N-p} - (1/2) * 1_{T₁} - 1_{T₀} ≤ 1_{Ω(N-p) ≤ 2}`. -/
theorem chen_pointwise_score_le {N p : ℕ} {Z Y : ℝ}
    (hZ1 : 1 ≤ Z) (hZY : Z ≤ Y) (hNY : (N : ℝ) < Z * Y ^ 3)
    (hp : p ∈ sievedPrimesReal N Z) :
    (1 : ℝ) -
      (1 / 2 : ℝ) * (((mediumPrimesReal N Z Y).filter (fun q => q ∣ N - p)).card : ℝ) -
      (((largePrimesReal N Z).filter (fun q => q ^ 2 ∣ N - p)).card : ℝ) -
      (1 / 2 : ℝ) * (if oneMediumTriple Z Y (N - p) then (1 : ℝ) else 0) -
      (if zeroMediumTriple Y (N - p) then (1 : ℝ) else 0) ≤
    if omegaMult (N - p) ≤ 2 then 1 else 0 := by
  simp only [sievedPrimesReal, Finset.mem_filter, Finset.mem_range] at hp
  rcases hp with ⟨hpN, hp_prime, hp_ndvd, hrough⟩
  set n := N - p
  have hn_pos : 0 < n := Nat.sub_pos_of_lt hpN
  have hn_lt : n < N := Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le p) hpN) hp_prime.pos
  by_cases hω : omegaMult n ≤ 2
  · simp only [hω, ↓reduceIte]
    have h1 : (0 : ℝ) ≤ (((mediumPrimesReal N Z Y).filter (fun q => q ∣ n)).card : ℝ) :=
      Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ (((largePrimesReal N Z).filter (fun q => q ^ 2 ∣ n)).card : ℝ) :=
      Nat.cast_nonneg _
    have h3 : (0 : ℝ) ≤ (if oneMediumTriple Z Y n then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    have h4 : (0 : ℝ) ≤ (if zeroMediumTriple Y n then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    linarith
  · simp only [hω, ↓reduceIte]
    have hω3 : 3 ≤ omegaMult n := by lia
    -- Case A: `n` has a square prime factor `q^2 ∣ n`
    by_cases hsq : ∃ q : ℕ, q.Prime ∧ q ^ 2 ∣ n
    · rcases hsq with ⟨q, hq_prime, hq_sq⟩
      have hq_dvd : q ∣ n := dvd_trans (dvd_pow_self q (by norm_num : 2 ≠ 0)) hq_sq
      have hq_lt : q < N := lt_of_le_of_lt (Nat.le_of_dvd hn_pos hq_dvd) hn_lt
      have hq_ndvd : ¬ q ∣ N := not_dvd_of_dvd_sub_ob hpN hp_prime hp_ndvd hq_prime hq_dvd
      have hq_gtZ : Z < (q : ℝ) := by
        by_contra hle
        exact hrough q hq_prime (le_of_not_gt hle) hq_dvd
      have hq_mem : q ∈ (largePrimesReal N Z).filter (fun q => q ^ 2 ∣ n) := by
        simp only [largePrimesReal, Finset.mem_filter, Finset.mem_range]
        exact ⟨⟨hq_lt, hq_prime, hq_ndvd, hq_gtZ⟩, hq_sq⟩
      have hcard_sq : (1 : ℝ) ≤ (((largePrimesReal N Z).filter (fun q => q ^ 2 ∣ n)).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨q, hq_mem⟩
      have h1 : (0 : ℝ) ≤ (((mediumPrimesReal N Z Y).filter (fun q => q ∣ n)).card : ℝ) :=
        Nat.cast_nonneg _
      have h3 : (0 : ℝ) ≤ (if oneMediumTriple Z Y n then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      have h4 : (0 : ℝ) ≤ (if zeroMediumTriple Y n then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      linarith
    · -- Case B: `n` is squarefree, so `L = n.primeFactorsList` is strictly increasing of length `≥ 3`
      push Not at hsq
      have hnodup : n.primeFactorsList.Nodup := nodup_primeFactorsList_of_no_sq hn_pos hsq
      have hsorted : n.primeFactorsList.Pairwise (· ≤ ·) := (Nat.primeFactorsList_sorted n).pairwise
      have hstrict : n.primeFactorsList.Pairwise (· < ·) := by
        refine (List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_)
        have hle := List.pairwise_iff_getElem.mp hsorted i j hi hj hij
        have hne : n.primeFactorsList[i] ≠ n.primeFactorsList[j] :=
          (List.nodup_iff_injective_getElem.mp hnodup).ne
            (show (⟨i, hi⟩ : Fin n.primeFactorsList.length) ≠ ⟨j, hj⟩ from
              fun h => Nat.ne_of_lt hij (congrArg Fin.val h))
        exact lt_of_le_of_ne hle hne
      have hprod : n.primeFactorsList.prod = n := Nat.prod_primeFactorsList hn_pos.ne'
      have hmem_props : ∀ r ∈ n.primeFactorsList,
          r.Prime ∧ r < N ∧ ¬ r ∣ N ∧ Z < (r : ℝ) := fun r hr => by
        have hrp := Nat.prime_of_mem_primeFactorsList hr
        have hrd := Nat.dvd_of_mem_primeFactorsList hr
        have hrl := lt_of_le_of_lt (Nat.le_of_dvd hn_pos hrd) hn_lt
        have hrn := not_dvd_of_dvd_sub_ob hpN hp_prime hp_ndvd hrp hrd
        have hrz : Z < (r : ℝ) := by
          by_contra hle; exact hrough r hrp (le_of_not_gt hle) hrd
        exact ⟨hrp, hrl, hrn, hrz⟩
      set M_n := (mediumPrimesReal N Z Y).filter (fun q => q ∣ n)
      by_cases hM2 : 2 ≤ M_n.card
      · have hM2R : (2 : ℝ) ≤ (M_n.card : ℝ) := by exact_mod_cast hM2
        have h2 : (0 : ℝ) ≤ (((largePrimesReal N Z).filter (fun q => q ^ 2 ∣ n)).card : ℝ) :=
          Nat.cast_nonneg _
        have h3 : (0 : ℝ) ≤ (if oneMediumTriple Z Y n then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        have h4 : (0 : ℝ) ≤ (if zeroMediumTriple Y n then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        linarith
      · -- So `M_n.card ≤ 1`! First rule out `omegaMult n ≥ 4` using `N < Z * Y^3`!
        have hM_le1 : M_n.card ≤ 1 := by lia
        have hlen_le3 : n.primeFactorsList.length ≤ 3 := by
          by_contra hgt3
          have h4 : 4 ≤ n.primeFactorsList.length := by lia
          match hL : n.primeFactorsList with
          | [] | [_] | [_, _] | [_, _, _] => simp [hL] at h4
          | a :: b :: c :: d :: rest =>
            rw [hL] at hstrict hprod
            have hab : a < b := (List.pairwise_cons.mp hstrict).1 b (by simp)
            have hbc : b < c := (List.pairwise_cons.mp (List.pairwise_cons.mp hstrict).2).1 c (by simp)
            have hcd : c < d :=
              (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hstrict).2).2).1 d (by simp)
            have haP := hmem_props a (by rw [hL]; simp)
            have hbP := hmem_props b (by rw [hL]; simp)
            have hcP := hmem_props c (by rw [hL]; simp)
            have hdP := hmem_props d (by rw [hL]; simp)
            have hb_gtY : Y < (b : ℝ) := by
              by_contra hb_leY
              have hb_leY' : (b : ℝ) ≤ Y := le_of_not_gt hb_leY
              have ha_leY' : (a : ℝ) ≤ Y := le_trans (by exact_mod_cast hab.le) hb_leY'
              have haM : a ∈ M_n := by
                simp only [M_n, mediumPrimesReal, Finset.mem_filter, Finset.mem_range]
                exact ⟨⟨haP.2.1, haP.1, haP.2.2.1, haP.2.2.2, ha_leY'⟩,
                  Nat.dvd_of_mem_primeFactorsList (by rw [hL]; simp)⟩
              have hbM : b ∈ M_n := by
                simp only [M_n, mediumPrimesReal, Finset.mem_filter, Finset.mem_range]
                exact ⟨⟨hbP.2.1, hbP.1, hbP.2.2.1, hbP.2.2.2, hb_leY'⟩,
                  Nat.dvd_of_mem_primeFactorsList (by rw [hL]; simp)⟩
              have hcard2 : 2 ≤ M_n.card := by
                have hsub : ({a, b} : Finset ℕ) ⊆ M_n := by
                  intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl <;> assumption
                have h2ab : ({a, b} : Finset ℕ).card = 2 := Finset.card_pair (Nat.ne_of_lt hab)
                exact h2ab ▸ Finset.card_le_card hsub
              lia
            have hc_gtY : Y < (c : ℝ) := lt_trans hb_gtY (by exact_mod_cast hbc)
            have hd_gtY : Y < (d : ℝ) := lt_trans hc_gtY (by exact_mod_cast hcd)
            have hrest_pos : 1 ≤ rest.prod := by
              have : ∀ x ∈ rest, 1 ≤ x := fun x hx =>
                (hmem_props x (by rw [hL]; simp [hx])).1.one_le
              clear hL hstrict hprod
              induction rest with
              | nil => simp
              | cons u tl ih =>
                simp only [List.prod_cons]
                exact Nat.mul_pos (this u (by simp)) (ih fun x hx => this x (by simp [hx]))
            have hprod_ge : a * b * c * d ≤ n := by
              rw [← hprod]
              simp only [List.prod_cons]
              calc a * b * c * d = a * (b * (c * (d * 1))) := by ring
                _ ≤ a * (b * (c * (d * rest.prod))) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
                    (Nat.mul_le_mul_left _ hrest_pos)))
            have hZpos : 0 < Z := lt_of_lt_of_le zero_lt_one hZ1
            have hYpos : 0 < Y := lt_of_lt_of_le hZpos hZY
            have hprodR : Z * Y ^ 3 < (n : ℝ) := by
              have h1 : Z * Y < (a : ℝ) * (b : ℝ) :=
                mul_lt_mul'' haP.2.2.2 hb_gtY hZpos.le hYpos.le
              have h2 : Y * Y < (c : ℝ) * (d : ℝ) :=
                mul_lt_mul'' hc_gtY hd_gtY hYpos.le hYpos.le
              have h3 : (Z * Y) * (Y * Y) < ((a : ℝ) * (b : ℝ)) * ((c : ℝ) * (d : ℝ)) :=
                mul_lt_mul'' h1 h2 (mul_nonneg hZpos.le hYpos.le) (mul_nonneg hYpos.le hYpos.le)
              have h4R : ((a * b * c * d : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hprod_ge
              push_cast at h4R
              linarith [show Z * Y ^ 3 = (Z * Y) * (Y * Y) by ring,
                show ((a : ℝ) * (b : ℝ)) * ((c : ℝ) * (d : ℝ)) = (a : ℝ) * (b : ℝ) * (c : ℝ) * (d : ℝ) by ring]
            have hnR : (n : ℝ) < (N : ℝ) := by exact_mod_cast hn_lt
            linarith
        -- Hence `n.primeFactorsList.length = 3`!
        have hlen3 : n.primeFactorsList.length = 3 := by
          unfold omegaMult at hω3
          lia
        match hL : n.primeFactorsList with
        | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [hL] at hlen3
        | [q, r, s] =>
          rw [hL] at hstrict hprod
          have hqr : q < r := (List.pairwise_cons.mp hstrict).1 r (by simp)
          have hrs : r < s := (List.pairwise_cons.mp (List.pairwise_cons.mp hstrict).2).1 s (by simp)
          have hqP := hmem_props q (by rw [hL]; simp)
          have hrP := hmem_props r (by rw [hL]; simp)
          have hsP := hmem_props s (by rw [hL]; simp)
          have hneq : n = q * r * s := by
            rw [← hprod]; simp [mul_assoc]
          have hr_gtY : Y < (r : ℝ) := by
            by_contra hr_leY
            have hr_leY' : (r : ℝ) ≤ Y := le_of_not_gt hr_leY
            have hq_leY' : (q : ℝ) ≤ Y := le_trans (by exact_mod_cast hqr.le) hr_leY'
            have hqM : q ∈ M_n := by
              simp only [M_n, mediumPrimesReal, Finset.mem_filter, Finset.mem_range]
              exact ⟨⟨hqP.2.1, hqP.1, hqP.2.2.1, hqP.2.2.2, hq_leY'⟩,
                Nat.dvd_of_mem_primeFactorsList (by rw [hL]; simp)⟩
            have hrM : r ∈ M_n := by
              simp only [M_n, mediumPrimesReal, Finset.mem_filter, Finset.mem_range]
              exact ⟨⟨hrP.2.1, hrP.1, hrP.2.2.1, hrP.2.2.2, hr_leY'⟩,
                Nat.dvd_of_mem_primeFactorsList (by rw [hL]; simp)⟩
            have hsub : ({q, r} : Finset ℕ) ⊆ M_n := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            have h2qr : 2 ≤ M_n.card :=
              (Finset.card_pair (Nat.ne_of_lt hqr)) ▸ Finset.card_le_card hsub
            lia
          by_cases hq_leY : (q : ℝ) ≤ Y
          · have hqM : q ∈ M_n := by
              simp only [M_n, mediumPrimesReal, Finset.mem_filter, Finset.mem_range]
              exact ⟨⟨hqP.2.1, hqP.1, hqP.2.2.1, hqP.2.2.2, hq_leY⟩,
                Nat.dvd_of_mem_primeFactorsList (by rw [hL]; simp)⟩
            have hM1 : (1 : ℝ) ≤ (M_n.card : ℝ) := by
              exact_mod_cast Finset.card_pos.mpr ⟨q, hqM⟩
            have hT1 : oneMediumTriple Z Y n :=
              ⟨q, r, s, hqP.1, hrP.1, hsP.1, hqP.2.2.2, hq_leY, hr_gtY, hrs, hneq⟩
            simp only [hT1, ↓reduceIte]
            have h2 : (0 : ℝ) ≤ (((largePrimesReal N Z).filter (fun q => q ^ 2 ∣ n)).card : ℝ) :=
              Nat.cast_nonneg _
            have h4 : (0 : ℝ) ≤ (if zeroMediumTriple Y n then (1 : ℝ) else 0) := by split_ifs <;> norm_num
            linarith
          · have hq_gtY : Y < (q : ℝ) := lt_of_not_ge hq_leY
            have hT0 : zeroMediumTriple Y n :=
              ⟨q, r, s, hqP.1, hrP.1, hsP.1, hq_gtY, hqr, hrs, hneq⟩
            simp only [hT0, ↓reduceIte]
            have h1 : (0 : ℝ) ≤ (M_n.card : ℝ) := Nat.cast_nonneg _
            have h2 : (0 : ℝ) ≤ (((largePrimesReal N Z).filter (fun q => q ^ 2 ∣ n)).card : ℝ) :=
              Nat.cast_nonneg _
            have h3 : (0 : ℝ) ≤ (if oneMediumTriple Z Y n then (1 : ℝ) else 0) := by split_ifs <;> norm_num
            linarith

/-- **Chen Pointwise Weighted Score Identity (BOTH `.quad` and `.linear`)**:
    For any `1 ≤ Z ≤ Y` with `N < Z * Y^3`,
    `ordinaryScore mode N Z Y - switchedTripleSum mode N Z Y ≤ weightedChenCount mode N`. -/
theorem chen_pointwise_weighted_ineq (mode : WeightMode) {N : ℕ} {Z Y : ℝ}
    (hZ1 : 1 ≤ Z) (hZY : Z ≤ Y) (hNY : (N : ℝ) < Z * Y ^ 3) :
    ordinaryScore mode N Z Y - switchedTripleSum mode N Z Y ≤ weightedChenCount mode N := by
  set A := sievedPrimesReal N Z
  set M := mediumPrimesReal N Z Y
  set L := largePrimesReal N Z
  have hw_nn : ∀ p ∈ A, 0 ≤ primeShiftWeight mode N p := fun p hp => by
    simp only [A, sievedPrimesReal, Finset.mem_filter, Finset.mem_range] at hp
    exact primeShiftWeight_nonneg mode hp.2.1.one_le hp.1.le
  -- Swap double sums via `Finset.sum_comm`
  have hcomm_med :
      ∑ p ∈ A, (((M.filter (fun q => q ∣ N - p)).card : ℝ) * primeShiftWeight mode N p) =
        ∑ q ∈ M, ∑ p ∈ A.filter (fun p => q ∣ N - p), primeShiftWeight mode N p := by
    have hcard : ∀ p ∈ A,
        (((M.filter (fun q => q ∣ N - p)).card : ℝ) * primeShiftWeight mode N p) =
          ∑ q ∈ M, if q ∣ N - p then primeShiftWeight mode N p else 0 := fun p _ => by
      rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hcard, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_filter]
  have hcomm_sq :
      ∑ p ∈ A, (((L.filter (fun q => q ^ 2 ∣ N - p)).card : ℝ) * primeShiftWeight mode N p) =
        ∑ q ∈ L, ∑ p ∈ A.filter (fun p => q ^ 2 ∣ N - p), primeShiftWeight mode N p := by
    have hcard : ∀ p ∈ A,
        (((L.filter (fun q => q ^ 2 ∣ N - p)).card : ℝ) * primeShiftWeight mode N p) =
          ∑ q ∈ L, if q ^ 2 ∣ N - p then primeShiftWeight mode N p else 0 := fun p _ => by
      rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hcard, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_filter]
  have hT1 :
      ∑ p ∈ A, ((if oneMediumTriple Z Y (N - p) then (1 : ℝ) else 0) * primeShiftWeight mode N p) =
        ∑ p ∈ A.filter (fun p => oneMediumTriple Z Y (N - p)), primeShiftWeight mode N p := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
  have hT0 :
      ∑ p ∈ A, ((if zeroMediumTriple Y (N - p) then (1 : ℝ) else 0) * primeShiftWeight mode N p) =
        ∑ p ∈ A.filter (fun p => zeroMediumTriple Y (N - p)), primeShiftWeight mode N p := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
  have hgood_sum :
      ∑ p ∈ A, ((if omegaMult (N - p) ≤ 2 then (1 : ℝ) else 0) * primeShiftWeight mode N p) ≤
        weightedChenCount mode N := by
    have heq :
        ∑ p ∈ A, ((if omegaMult (N - p) ≤ 2 then (1 : ℝ) else 0) * primeShiftWeight mode N p) =
          ∑ p ∈ A.filter (fun p => omegaMult (N - p) ≤ 2), primeShiftWeight mode N p := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
    rw [heq]
    unfold weightedChenCount
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro p hp
      simp only [A, sievedPrimesReal, Finset.mem_filter, Finset.mem_range] at hp ⊢
      exact ⟨hp.1.1, hp.1.2.1, Nat.sub_pos_of_lt hp.1.1, hp.2⟩
    · intro p hp _
      simp only [Finset.mem_filter, Finset.mem_range] at hp
      exact primeShiftWeight_nonneg mode hp.2.1.one_le hp.1.le
  have hpoint :
      ∑ p ∈ A,
        ((1 : ℝ) -
          (1 / 2 : ℝ) * (((M.filter (fun q => q ∣ N - p)).card : ℝ)) -
          (((L.filter (fun q => q ^ 2 ∣ N - p)).card : ℝ)) -
          (1 / 2 : ℝ) * (if oneMediumTriple Z Y (N - p) then (1 : ℝ) else 0) -
          (if zeroMediumTriple Y (N - p) then (1 : ℝ) else 0)) * primeShiftWeight mode N p ≤
      ∑ p ∈ A, (if omegaMult (N - p) ≤ 2 then (1 : ℝ) else 0) * primeShiftWeight mode N p :=
    Finset.sum_le_sum fun p hp =>
      mul_le_mul_of_nonneg_right (chen_pointwise_score_le hZ1 hZY hNY hp) (hw_nn p hp)
  have hlhs_eq :
      ∑ p ∈ A,
        ((1 : ℝ) -
          (1 / 2 : ℝ) * (((M.filter (fun q => q ∣ N - p)).card : ℝ)) -
          (((L.filter (fun q => q ^ 2 ∣ N - p)).card : ℝ)) -
          (1 / 2 : ℝ) * (if oneMediumTriple Z Y (N - p) then (1 : ℝ) else 0) -
          (if zeroMediumTriple Y (N - p) then (1 : ℝ) else 0)) * primeShiftWeight mode N p =
      ordinaryScore mode N Z Y - switchedTripleSum mode N Z Y := by
    have hexp : ∀ p ∈ A,
        ((1 : ℝ) -
          (1 / 2 : ℝ) * (((M.filter (fun q => q ∣ N - p)).card : ℝ)) -
          (((L.filter (fun q => q ^ 2 ∣ N - p)).card : ℝ)) -
          (1 / 2 : ℝ) * (if oneMediumTriple Z Y (N - p) then (1 : ℝ) else 0) -
          (if zeroMediumTriple Y (N - p) then (1 : ℝ) else 0)) * primeShiftWeight mode N p =
        primeShiftWeight mode N p -
          (1 / 2 : ℝ) * ((((M.filter (fun q => q ∣ N - p)).card : ℝ)) * primeShiftWeight mode N p) -
          ((((L.filter (fun q => q ^ 2 ∣ N - p)).card : ℝ)) * primeShiftWeight mode N p) -
          (1 / 2 : ℝ) * ((if oneMediumTriple Z Y (N - p) then (1 : ℝ) else 0) * primeShiftWeight mode N p) -
          ((if zeroMediumTriple Y (N - p) then (1 : ℝ) else 0) * primeShiftWeight mode N p) := fun p _ => by
      ring
    rw [Finset.sum_congr rfl hexp,
      Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hcomm_med, hcomm_sq, hT1, hT0]
    unfold ordinaryScore switchedTripleSum
    ring
  rw [← hlhs_eq]
  exact hpoint.trans hgood_sum

/-- Strict Chen weighted inequality (excluding `p = N - 1`, so `N - p ≥ 2` is prime or semiprime). -/
theorem chen_pointwise_weighted_strict_ineq (mode : WeightMode) {N : ℕ} {Z Y : ℝ}
    (hZ1 : 1 ≤ Z) (hZY : Z ≤ Y) (hNY : (N : ℝ) < Z * Y ^ 3) :
    ordinaryScore mode N Z Y - switchedTripleSum mode N Z Y -
      (if (N - 1).Prime ∧ 1 ≤ N then primeShiftWeight mode N (N - 1) else 0) ≤
      weightedChenCountStrict mode N := by
  have hbase := chen_pointwise_weighted_ineq mode hZ1 hZY hNY
  have hdiff : weightedChenCount mode N ≤
      weightedChenCountStrict mode N +
        (if (N - 1).Prime ∧ 1 ≤ N then primeShiftWeight mode N (N - 1) else 0) := by
    unfold weightedChenCount weightedChenCountStrict
    set S_all := (Finset.range N).filter (fun p => p.Prime ∧ 0 < N - p ∧ omegaMult (N - p) ≤ 2)
    set S_str := (Finset.range N).filter (fun p => p.Prime ∧ 2 ≤ N - p ∧ omegaMult (N - p) ≤ 2)
    have hsplit : S_all = S_str ∪ S_all.filter (fun p => ¬ (2 ≤ N - p)) := by
      ext p
      simp only [S_all, S_str, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      constructor
      · intro h
        by_cases h2 : 2 ≤ N - p
        · exact Or.inl ⟨h.1, h.2.1, h2, h.2.2.2⟩
        · exact Or.inr ⟨h, h2⟩
      · rintro (⟨h1, h2, h3, h4⟩ | ⟨h, _⟩)
        · exact ⟨h1, h2, by lia, h4⟩
        · exact h
    have hdisj : Disjoint S_str (S_all.filter (fun p => ¬ (2 ≤ N - p))) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact (Finset.mem_filter.mp hp2).2 (Finset.mem_filter.mp hp1).2.2.1
    rw [hsplit, Finset.sum_union hdisj]
    have hrem_le :
        ∑ p ∈ S_all.filter (fun p => ¬ (2 ≤ N - p)), primeShiftWeight mode N p ≤
          if (N - 1).Prime ∧ 1 ≤ N then primeShiftWeight mode N (N - 1) else 0 := by
      by_cases hcond : (N - 1).Prime ∧ 1 ≤ N
      · simp only [hcond]
        have hsub : S_all.filter (fun p => ¬ (2 ≤ N - p)) ⊆ {N - 1} := by
          intro p hp
          simp only [S_all, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton] at hp ⊢
          lia
        calc
          ∑ p ∈ S_all.filter (fun p => ¬ (2 ≤ N - p)), primeShiftWeight mode N p
              ≤ ∑ p ∈ ({N - 1} : Finset ℕ), primeShiftWeight mode N p :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => by
              simp only [Finset.mem_singleton] at hp
              subst hp
              exact primeShiftWeight_nonneg mode hcond.1.one_le (Nat.sub_le N 1)
          _ = primeShiftWeight mode N (N - 1) := by simp
      · simp only [hcond, ite_false]
        have hempty : S_all.filter (fun p => ¬ (2 ≤ N - p)) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro p hp
          simp only [S_all, Finset.mem_filter, Finset.mem_range] at hp
          have hpeq : p = N - 1 := by lia
          have hN1 : 1 ≤ N := by lia
          subst hpeq
          exact hcond ⟨hp.1.2.1, hN1⟩
        rw [hempty]
        simp
    linarith
  linarith

/-- Positivity of `weightedChenCount` guarantees a Chen `1 + 2` representation `N = p + (N - p)`. -/
theorem exists_prime_add_omegaMult_le_two_of_weightedChenCount_pos
    {mode : WeightMode} {N : ℕ} (hpos : 0 < weightedChenCount mode N) :
    ∃ p : ℕ, p < N ∧ p.Prime ∧ 0 < N - p ∧ omegaMult (N - p) ≤ 2 := by
  unfold weightedChenCount at hpos
  by_contra hnone
  push Not at hnone
  have hzero :
      ∑ p ∈ (Finset.range N).filter (fun p => p.Prime ∧ 0 < N - p ∧ omegaMult (N - p) ≤ 2),
        primeShiftWeight mode N p = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    exact absurd hp.2.2.2 (not_le.mpr (hnone p hp.1 hp.2.1 hp.2.2.1))
  linarith

/-- Positivity of `weightedChenCountStrict` guarantees `N = p + m` with `p` prime and `m`
    either prime or a product of two primes (`2 ≤ m ∧ Ω(m) ≤ 2`). -/
theorem exists_prime_add_prime_or_semiprime_of_strict_pos
    {mode : WeightMode} {N : ℕ} (hpos : 0 < weightedChenCountStrict mode N) :
    ∃ p m : ℕ, p.Prime ∧ p + m = N ∧ 2 ≤ m ∧ omegaMult m ≤ 2 ∧
      (m.Prime ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ m = q * r) := by
  unfold weightedChenCountStrict at hpos
  have hne : ((Finset.range N).filter (fun p => p.Prime ∧ 2 ≤ N - p ∧ omegaMult (N - p) ≤ 2)).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    simp [hempty] at hpos
  rcases hne with ⟨p, hp⟩
  simp only [Finset.mem_filter, Finset.mem_range] at hp
  refine ⟨p, N - p, hp.2.1, Nat.add_sub_of_le hp.1.le, hp.2.2.1, hp.2.2.2, ?_⟩
  set m := N - p
  have hm_ne0 : m ≠ 0 := by lia
  have hm_ne1 : m ≠ 1 := by lia
  have hprod : m.primeFactorsList.prod = m := Nat.prod_primeFactorsList hm_ne0
  have hlen : m.primeFactorsList.length ≤ 2 := hp.2.2.2
  match hL : m.primeFactorsList with
  | [] =>
    rw [hL] at hprod
    simp at hprod
    exact absurd hprod.symm hm_ne1
  | [q] =>
    left
    have hq_mem : q ∈ m.primeFactorsList := by rw [hL]; simp
    have hq_eq : q = m := by rw [hL] at hprod; simpa using hprod
    rw [← hq_eq]
    exact Nat.prime_of_mem_primeFactorsList hq_mem
  | [q, r] =>
    right
    have hq_mem : q ∈ m.primeFactorsList := by rw [hL]; simp
    have hr_mem : r ∈ m.primeFactorsList := by rw [hL]; simp
    have hqr_eq : q * r = m := by rw [hL] at hprod; simpa using hprod
    exact ⟨q, r, Nat.prime_of_mem_primeFactorsList hq_mem,
      Nat.prime_of_mem_primeFactorsList hr_mem, hqr_eq.symm⟩
  | _ :: _ :: _ :: _ =>
    simp [hL] at hlen

/-! ## Section 3: Logarithmic Prime-Bin Partition, Square Tail & Endpoint Discrepancy -/

/-- Primes `q < N` coprime to `N` in the `j`-th logarithmic bin `(exp((j-1)/stepInv), exp(j/stepInv)]`. -/
def primeBinSet (N stepInv j : ℕ) : Finset ℕ :=
  (Finset.range N).filter fun q =>
    q.Prime ∧ ¬ q ∣ N ∧
    Real.exp (((j - 1 : ℕ) : ℝ) / (stepInv : ℝ)) < (q : ℝ) ∧
    (q : ℝ) ≤ Real.exp ((j : ℝ) / (stepInv : ℝ))

/-- Exact pairwise-disjoint decomposition of `mediumPrimesReal N (exp(a/s)) (exp(b/s))`
    into logarithmic bins `j ∈ [a + 1, b]`. -/
theorem sum_mediumPrimes_eq_sum_bins {N stepInv a b : ℕ} (hsi : 0 < stepInv) (hab : a ≤ b)
    (f : ℕ → ℝ) :
    (∑ q ∈ mediumPrimesReal N (Real.exp ((a : ℝ) / (stepInv : ℝ)))
        (Real.exp ((b : ℝ) / (stepInv : ℝ))), f q) =
      ∑ j ∈ Finset.Ico (a + 1) (b + 1), ∑ q ∈ primeBinSet N stepInv j, f q := by
  have hsiR : (0 : ℝ) < (stepInv : ℝ) := Nat.cast_pos.mpr hsi
  induction b, hab using Nat.le_induction with
  | base =>
    simp only [Finset.Ico_self, Finset.sum_empty]
    apply Finset.sum_eq_zero
    intro q hq
    simp only [mediumPrimesReal, Finset.mem_filter] at hq
    linarith [hq.2.2.2.1, hq.2.2.2.2]
  | succ k hak ih =>
    have hsplit_ico : Finset.Ico (a + 1) (k + 1 + 1) =
        insert (k + 1) (Finset.Ico (a + 1) (k + 1)) := by
      ext j
      simp only [Finset.mem_Ico, Finset.mem_insert]
      lia
    have hnotmem : k + 1 ∉ Finset.Ico (a + 1) (k + 1) := by simp
    rw [hsplit_ico, Finset.sum_insert hnotmem, ← ih]
    have hset : mediumPrimesReal N (Real.exp ((a : ℝ) / (stepInv : ℝ)))
          (Real.exp (((k + 1 : ℕ) : ℝ) / (stepInv : ℝ))) =
        primeBinSet N stepInv (k + 1) ∪
          mediumPrimesReal N (Real.exp ((a : ℝ) / (stepInv : ℝ)))
            (Real.exp ((k : ℝ) / (stepInv : ℝ))) := by
      ext q
      simp only [mediumPrimesReal, primeBinSet, Finset.mem_union, Finset.mem_filter,
        Finset.mem_range, Nat.add_sub_cancel]
      have hmono : Real.exp ((a : ℝ) / (stepInv : ℝ)) ≤ Real.exp ((k : ℝ) / (stepInv : ℝ)) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hak) hsiR.le)
      have hmono2 : Real.exp ((k : ℝ) / (stepInv : ℝ)) ≤
          Real.exp (((k + 1 : ℕ) : ℝ) / (stepInv : ℝ)) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hsiR.le)
      constructor
      · rintro ⟨hqN, hqp, hqn, hqa, hqk1⟩
        by_cases hqk : (q : ℝ) ≤ Real.exp ((k : ℝ) / (stepInv : ℝ))
        · exact Or.inr ⟨hqN, hqp, hqn, hqa, hqk⟩
        · exact Or.inl ⟨hqN, hqp, hqn, lt_of_not_ge hqk, hqk1⟩
      · rintro (⟨hqN, hqp, hqn, hqk, hqk1⟩ | ⟨hqN, hqp, hqn, hqa, hqk⟩)
        · exact ⟨hqN, hqp, hqn, lt_of_le_of_lt hmono hqk, hqk1⟩
        · exact ⟨hqN, hqp, hqn, hqa, hqk.trans hmono2⟩
    have hdisj : Disjoint (primeBinSet N stepInv (k + 1))
        (mediumPrimesReal N (Real.exp ((a : ℝ) / (stepInv : ℝ)))
          (Real.exp ((k : ℝ) / (stepInv : ℝ)))) := by
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      simp only [primeBinSet, mediumPrimesReal, Finset.mem_filter, Nat.add_sub_cancel] at hq1 hq2
      linarith [hq1.2.2.2.1, hq2.2.2.2.2]
    rw [hset, Finset.sum_union hdisj]

/-- Exact split of `largePrimesReal N (exp(z/s))` into logarithmic bins `j ∈ [z+1, c]` plus tail `> exp(c/s)`. -/
theorem sum_largePrimes_eq_sum_bins_add_tail {N stepInv z c : ℕ} (hsi : 0 < stepInv) (hzc : z ≤ c)
    (f : ℕ → ℝ) :
    (∑ q ∈ largePrimesReal N (Real.exp ((z : ℝ) / (stepInv : ℝ))), f q) =
      (∑ j ∈ Finset.Ico (z + 1) (c + 1), ∑ q ∈ primeBinSet N stepInv j, f q) +
      ∑ q ∈ largePrimesReal N (Real.exp ((c : ℝ) / (stepInv : ℝ))), f q := by
  rw [← sum_mediumPrimes_eq_sum_bins hsi hzc f]
  have hsiR : (0 : ℝ) < (stepInv : ℝ) := Nat.cast_pos.mpr hsi
  have hmono : Real.exp ((z : ℝ) / (stepInv : ℝ)) ≤ Real.exp ((c : ℝ) / (stepInv : ℝ)) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hzc) hsiR.le)
  have hset : largePrimesReal N (Real.exp ((z : ℝ) / (stepInv : ℝ))) =
      mediumPrimesReal N (Real.exp ((z : ℝ) / (stepInv : ℝ))) (Real.exp ((c : ℝ) / (stepInv : ℝ))) ∪
      largePrimesReal N (Real.exp ((c : ℝ) / (stepInv : ℝ))) := by
    ext q
    simp only [largePrimesReal, mediumPrimesReal, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hqN, hqp, hqn, hqz⟩
      by_cases hqc : (q : ℝ) ≤ Real.exp ((c : ℝ) / (stepInv : ℝ))
      · exact Or.inl ⟨hqN, hqp, hqn, hqz, hqc⟩
      · exact Or.inr ⟨hqN, hqp, hqn, lt_of_not_ge hqc⟩
    · rintro (⟨hqN, hqp, hqn, hqz, _⟩ | ⟨hqN, hqp, hqn, hqc⟩)
      · exact ⟨hqN, hqp, hqn, hqz⟩
      · exact ⟨hqN, hqp, hqn, lt_of_le_of_lt hmono hqc⟩
  have hdisj : Disjoint
      (mediumPrimesReal N (Real.exp ((z : ℝ) / (stepInv : ℝ))) (Real.exp ((c : ℝ) / (stepInv : ℝ))))
      (largePrimesReal N (Real.exp ((c : ℝ) / (stepInv : ℝ)))) := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    simp only [mediumPrimesReal, largePrimesReal, Finset.mem_filter] at hq1 hq2
    linarith [hq1.2.2.2.2, hq2.2.2.2]
  rw [hset, Finset.sum_union hdisj]

/-! ### Unimodal Odd-Multiple Riemann-Sum Bound for the Unsieved Square Tail -/

private theorem sum_odd_nat (K : ℕ) :
    ∑ m ∈ Finset.range K, (2 * (m : ℝ) + 1) = (K : ℝ) ^ 2 := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private theorem sum_odd_sq_nat (K : ℕ) :
    ∑ m ∈ Finset.range K, (2 * (m : ℝ) + 1) ^ 2 = (K : ℝ) * (4 * (K : ℝ) ^ 2 - 1) / 3 := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- **Exact Unimodal Odd-Multiple Riemann-Sum Bound**:
    For both `.quad` and `.linear`, summing `modeWeight mode (1 - (2m + 1) * δ)` over all
    `m ∈ range K` with `(2 * K - 1) * δ < 1` (`0 < δ < 1`) satisfies:
    `∑_{m < K} w(1 - (2m + 1) * δ) ≤ (1 / modeNormConst mode) / (2 * δ) + modeWeightMax mode`. -/
theorem sum_odd_multiples_modeWeight_le (mode : WeightMode) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {K : ℕ} (hK : ∀ m < K, ((2 * m + 1 : ℕ) : ℝ) * δ < 1) :
    (∑ m ∈ Finset.range K, modeWeight mode (1 - ((2 * m + 1 : ℕ) : ℝ) * δ)) ≤
      (1 / modeNormConst mode) / (2 * δ) + modeWeightMax mode := by
  cases K with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    have h1 : (0 : ℝ) < (1 / modeNormConst mode) / (2 * δ) :=
      div_pos (div_pos zero_lt_one (modeNormConst_pos mode)) (by linarith)
    linarith [modeWeightMax_pos mode]
  | succ k =>
    have hlast : (2 * (k : ℝ) + 1) * δ < 1 := by
      have h := hK k (Nat.lt_succ_self k)
      push_cast at h
      exact h
    set K_R : ℝ := ((k + 1 : ℕ) : ℝ)
    have hK_eq : K_R = (k : ℝ) + 1 := by simp [K_R]
    have h2K_sub : (2 * K_R - 1) * δ < 1 := by rw [hK_eq]; linarith
    cases mode with
    | linear =>
      simp only [modeWeight, modeNormConst, modeWeightMax, sub_sub_cancel]
      have hsum : (∑ m ∈ Finset.range (k + 1), ((2 * m + 1 : ℕ) : ℝ) * δ) = K_R ^ 2 * δ := by
        rw [← Finset.sum_mul]
        have heq : (∑ m ∈ Finset.range (k + 1), ((2 * m + 1 : ℕ) : ℝ)) = K_R ^ 2 := by
          simpa [K_R] using sum_odd_nat (k + 1)
        rw [heq]
      rw [hsum]
      -- `2 * K_R * δ < 1 + δ` ⇒ `4 * K_R^2 * δ^2 < (1 + δ)^2 = 1 + 2*δ + δ^2 < 1 + 4*δ`
      have h2Kδ : 2 * K_R * δ < 1 + δ := by linarith
      have hK_nn : 0 ≤ K_R := Nat.cast_nonneg _
      have hsq : (2 * K_R * δ) ^ 2 ≤ (1 + δ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h2Kδ.le 2
      have htarget : K_R ^ 2 * δ ≤ (1 / 2 : ℝ) / (2 * δ) + 1 := by
        have h4δ : 0 < 4 * δ := by linarith
        rw [show (1 / 2 : ℝ) / (2 * δ) + 1 = (1 + 4 * δ) / (4 * δ) by field_simp [hδ0.ne']; ring]
        rw [le_div_iff₀ h4δ]
        nlinarith
      exact htarget
    | quad =>
      simp only [modeWeight, modeNormConst, modeWeightMax]
      have hterm : ∀ m ∈ Finset.range (k + 1),
          (1 - ((2 * m + 1 : ℕ) : ℝ) * δ) * (1 - (1 - ((2 * m + 1 : ℕ) : ℝ) * δ)) =
            (2 * (m : ℝ) + 1) * δ - (2 * (m : ℝ) + 1) ^ 2 * δ ^ 2 := fun m _ => by
        push_cast; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        sum_odd_nat, sum_odd_sq_nat]
      change K_R ^ 2 * δ - K_R * (4 * K_R ^ 2 - 1) / 3 * δ ^ 2 ≤ (1 / 6 : ℝ) / (2 * δ) + 1 / 4
      have hrhs : (1 / 6 : ℝ) / (2 * δ) + 1 / 4 = 1 / (12 * δ) + 1 / 4 := by
        field_simp [hδ0.ne']; ring
      rw [hrhs]
      by_cases hk0 : k = 0
      · subst hk0
        have hK1 : K_R = 1 := by simp [K_R]
        rw [hK1]
        have h12 : 0 ≤ 1 / (12 * δ) := by positivity
        nlinarith [sq_nonneg (δ - 1 / 2)]
      · -- For `k ≥ 1`, `K_R ≥ 2`, so `3 * δ ≤ (2*K_R - 1)*δ < 1`, hence `δ < 1/3` and `K_R * δ < 2/3`!
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
        have hK2 : 2 ≤ K_R := by rw [hK_eq]; linarith
        have h3δ : 3 * δ < 1 := by nlinarith
        have hKδ : K_R * δ < 2 / 3 := by nlinarith
        have hKδ_nn : 0 ≤ K_R * δ := by positivity
        -- Identity: `1/(12*δ) - ((K_R*δ)^2 - (4/3)*(K_R*δ)^3)/δ = (1 - 2*K_R*δ)^2 * (1 + 4*K_R*δ) / (12*δ) ≥ 0`
        have hcubic : (K_R * δ) ^ 2 - (4 / 3 : ℝ) * (K_R * δ) ^ 3 ≤ 1 / 12 := by
          have hfac : 1 / 12 - ((K_R * δ) ^ 2 - (4 / 3 : ℝ) * (K_R * δ) ^ 3) =
              (1 - 2 * (K_R * δ)) ^ 2 * (1 + 4 * (K_R * δ)) / 12 := by ring
          have hnn : 0 ≤ (1 - 2 * (K_R * δ)) ^ 2 * (1 + 4 * (K_R * δ)) / 12 := by positivity
          linarith
        have hdiv : ((K_R * δ) ^ 2 - (4 / 3 : ℝ) * (K_R * δ) ^ 3) / δ ≤ 1 / (12 * δ) := by
          have h1 := div_le_div_of_nonneg_right hcubic hδ0.le
          have h2 : (1 / 12 : ℝ) / δ = 1 / (12 * δ) := by field_simp [hδ0.ne']
          linarith
        have hrem : K_R * δ ^ 2 / 3 ≤ 1 / 4 := by nlinarith
        have hsplit : K_R ^ 2 * δ - K_R * (4 * K_R ^ 2 - 1) / 3 * δ ^ 2 =
            ((K_R * δ) ^ 2 - (4 / 3 : ℝ) * (K_R * δ) ^ 3) / δ + K_R * δ ^ 2 / 3 := by
          field_simp [hδ0.ne']; ring
        linarith

/-- **Unsieved Square Tail Bound**:
    For `Even N` (`4 ≤ N`) and any cutoff `T ≥ 1`, summing `primeShiftWeight mode N p` over
    all `q ∈ largePrimesReal N T` and `p ∈ sievedPrimesReal N Z` with `q^2 ∣ N - p` is bounded by:
    `(log N / 2) * (∑_{q ∈ largePrimesReal N T} 1 / q^2) * X(mode, N) + modeWeightMax mode * √N * log N`. -/
theorem unsieved_square_tail_bound (mode : WeightMode) {N : ℕ} (heven : Even N) (hN4 : 4 ≤ N)
    {Z T : ℝ} :
    (∑ q ∈ largePrimesReal N T,
      ∑ p ∈ (sievedPrimesReal N Z).filter (fun p => q ^ 2 ∣ N - p), primeShiftWeight mode N p) ≤
      (Real.log (N : ℝ) / 2) *
        (∑ q ∈ largePrimesReal N T, (1 : ℝ) / ((q : ℝ) ^ 2)) * modeVolumeX mode (N : ℝ) +
      modeWeightMax mode * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
  have hNpos : 0 < N := by lia
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by lia : 1 ≤ N))
  -- Split `largePrimesReal N T` into `q^2 < N` (the only `q` with nonempty fiber!) and `N ≤ q^2`
  have hper_q : ∀ q ∈ largePrimesReal N T,
      (∑ p ∈ (sievedPrimesReal N Z).filter (fun p => q ^ 2 ∣ N - p), primeShiftWeight mode N p) ≤
        if q ^ 2 < N then
          Real.log (N : ℝ) * (modeVolumeX mode (N : ℝ) / (2 * (q : ℝ) ^ 2) + modeWeightMax mode)
        else 0 := by
    intro q hq
    simp only [largePrimesReal, Finset.mem_filter, Finset.mem_range] at hq
    rcases hq with ⟨_, hq_prime, hq_ndvd, _⟩
    by_cases hq2N : q ^ 2 < N
    · simp only [hq2N, ↓reduceIte]
      have hq2_pos : 0 < q ^ 2 := pow_pos hq_prime.pos 2
      have hq_odd : Odd q := hq_prime.odd_of_ne_two fun h2 => by
        subst h2; exact hq_ndvd (even_iff_two_dvd.mp heven)
      set K := ((N - 1) / q ^ 2 + 1) / 2
      -- Map each `p` in the fiber injectively into `m ∈ Finset.range K` via `N - p = (2m + 1) * q^2`
      let S_q := (sievedPrimesReal N Z).filter (fun p => q ^ 2 ∣ N - p)
      have hmap_in : ∀ p ∈ S_q,
          ∃ m ∈ Finset.range K, N - p = (2 * m + 1) * q ^ 2 := by
        intro p hp
        simp only [S_q, sievedPrimesReal, Finset.mem_filter, Finset.mem_range] at hp
        rcases hp with ⟨⟨hpN, hp_prime, hp_ndvd, _⟩, ⟨k, hk⟩⟩
        have hp_odd : Odd p := hp_prime.odd_of_ne_two fun h2 => by
          subst h2; exact hp_ndvd (even_iff_two_dvd.mp heven)
        have hNp_pos : 0 < N - p := Nat.sub_pos_of_lt hpN
        have hNp_odd : Odd (N - p) := by
          rcases heven with ⟨a, ha⟩
          rcases hp_odd with ⟨b, hb⟩
          refine ⟨a - b - 1, ?_⟩
          lia
        have hk_odd : Odd k := by
          rw [mul_comm] at hk
          rw [hk] at hNp_odd
          exact (Nat.odd_mul.mp hNp_odd).1
        rcases hk_odd with ⟨m, rfl⟩
        have hNp_le : N - p ≤ N - 1 := by lia
        have h2m1_le : 2 * m + 1 ≤ (N - 1) / q ^ 2 := by
          rw [Nat.le_div_iff_mul_le hq2_pos]
          rw [mul_comm] at hk
          lia
        exact ⟨m, Finset.mem_range.mpr (by lia), by rw [mul_comm]; exact hk⟩
      -- Bound `primeShiftWeight` by `log N * modeWeight (1 - (2m+1)*q^2/N)` and sum over `m ∈ range K`
      have hstep1 :
          ∑ p ∈ S_q, primeShiftWeight mode N p ≤
            Real.log (N : ℝ) *
              ∑ m ∈ Finset.range K, modeWeight mode (1 - ((2 * m + 1 : ℕ) : ℝ) * ((q ^ 2 : ℕ) : ℝ) / (N : ℝ)) := by
        rw [Finset.mul_sum]
        let φ : ℕ → ℕ := fun p => ((N - p) / q ^ 2 - 1) / 2
        have hφ_maps : ∀ p ∈ S_q, φ p ∈ Finset.range K := fun p hp => by
          rcases hmap_in p hp with ⟨m, hmK, hmEq⟩
          have hdiv : (N - p) / q ^ 2 = 2 * m + 1 := by
            rw [hmEq, Nat.mul_div_cancel _ hq2_pos]
          have hφ_eq : φ p = m := by dsimp [φ]; rw [hdiv]; lia
          rwa [hφ_eq]
        have hφ_inj : Set.InjOn φ (S_q : Set ℕ) := by
          intro p₁ hp₁ p₂ hp₂ heq
          rcases hmap_in p₁ hp₁ with ⟨m₁, _, hm₁⟩
          rcases hmap_in p₂ hp₂ with ⟨m₂, _, hm₂⟩
          have h1 : φ p₁ = m₁ := by dsimp [φ]; rw [hm₁, Nat.mul_div_cancel _ hq2_pos]; lia
          have h2 : φ p₂ = m₂ := by dsimp [φ]; rw [hm₂, Nat.mul_div_cancel _ hq2_pos]; lia
          have hm12 : m₁ = m₂ := by rw [← h1, ← h2, heq]
          have hsub_eq : N - p₁ = N - p₂ := by rw [hm₁, hm₂, hm12]
          have hp₁N : p₁ < N := (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).1)
          have hp₂N : p₂ < N := (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).1)
          lia
        calc
          ∑ p ∈ S_q, primeShiftWeight mode N p
              ≤ ∑ p ∈ S_q, Real.log (N : ℝ) *
                  modeWeight mode (1 - ((2 * φ p + 1 : ℕ) : ℝ) * ((q ^ 2 : ℕ) : ℝ) / (N : ℝ)) := by
                refine Finset.sum_le_sum fun p hp => ?_
                rcases hmap_in p hp with ⟨m, _, hmEq⟩
                have hφ_eq : φ p = m := by dsimp [φ]; rw [hmEq, Nat.mul_div_cancel _ hq2_pos]; lia
                rw [hφ_eq]
                have hpN : p < N := (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
                have hp_prime : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
                have harg : (p : ℝ) / (N : ℝ) =
                    1 - ((2 * m + 1 : ℕ) : ℝ) * ((q ^ 2 : ℕ) : ℝ) / (N : ℝ) := by
                  have hNpR : (N : ℝ) - (p : ℝ) = ((2 * m + 1 : ℕ) : ℝ) * ((q ^ 2 : ℕ) : ℝ) := by
                    have hcast : ((N - p : ℕ) : ℝ) = (((2 * m + 1) * q ^ 2 : ℕ) : ℝ) := by
                      exact_mod_cast hmEq
                    rw [Nat.cast_sub hpN.le, Nat.cast_mul] at hcast
                    exact hcast
                  field_simp [hNR.ne']
                  linarith
                unfold primeShiftWeight
                rw [harg]
                have hw_nn : 0 ≤ modeWeight mode ((p : ℝ) / (N : ℝ)) :=
                  modeWeight_nonneg mode (div_nonneg (Nat.cast_nonneg p) hNR.le)
                    ((div_le_one hNR).mpr (by exact_mod_cast hpN.le))
                rw [← harg]
                exact mul_le_mul_of_nonneg_right
                  (Real.log_le_log (Nat.cast_pos.mpr hp_prime.pos) (by exact_mod_cast hpN.le)) hw_nn
          _ = ∑ m ∈ S_q.image φ,
                Real.log (N : ℝ) *
                  modeWeight mode (1 - ((2 * m + 1 : ℕ) : ℝ) * ((q ^ 2 : ℕ) : ℝ) / (N : ℝ)) :=
                (Finset.sum_image (f := fun m => Real.log (N : ℝ) *
                  modeWeight mode (1 - ((2 * m + 1 : ℕ) : ℝ) * ((q ^ 2 : ℕ) : ℝ) / (N : ℝ)))
                  (fun a ha b hb h => hφ_inj ha hb h)).symm
          _ ≤ ∑ m ∈ Finset.range K,
                Real.log (N : ℝ) *
                  modeWeight mode (1 - ((2 * m + 1 : ℕ) : ℝ) * ((q ^ 2 : ℕ) : ℝ) / (N : ℝ)) := by
                refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
                · intro m hm
                  rcases Finset.mem_image.mp hm with ⟨p, hp, rfl⟩
                  exact hφ_maps p hp
                · intro m hm _
                  have hmK : m < K := Finset.mem_range.mp hm
                  have hmul_lt : (2 * m + 1) * q ^ 2 < N := by
                    have h1 : 2 * m + 1 ≤ (N - 1) / q ^ 2 := by lia
                    have h2 := Nat.mul_le_mul_right (q ^ 2) h1
                    have h3 := Nat.div_mul_le_self (N - 1) (q ^ 2)
                    lia
                  have hu1 : ((2 * m + 1 : ℕ) : ℝ) * ((q ^ 2 : ℕ) : ℝ) / (N : ℝ) ≤ 1 := by
                    rw [div_le_one hNR]
                    exact_mod_cast hmul_lt.le
                  have hu0 : 0 ≤ ((2 * m + 1 : ℕ) : ℝ) * ((q ^ 2 : ℕ) : ℝ) / (N : ℝ) := by positivity
                  exact mul_nonneg hlogN_nn (modeWeight_nonneg mode (by linarith) (by linarith))
      set δ : ℝ := ((q ^ 2 : ℕ) : ℝ) / (N : ℝ)
      have hδ0 : 0 < δ := div_pos (Nat.cast_pos.mpr hq2_pos) hNR
      have hδ1 : δ < 1 := (div_lt_one hNR).mpr (by exact_mod_cast hq2N)
      have hK_lt : ∀ m < K, ((2 * m + 1 : ℕ) : ℝ) * δ < 1 := fun m hm => by
        have h1 : 2 * m + 1 ≤ (N - 1) / q ^ 2 := by lia
        have h2 : (2 * m + 1) * q ^ 2 < N := by
          have := Nat.mul_le_mul_right (q ^ 2) h1
          have := Nat.div_mul_le_self (N - 1) (q ^ 2)
          lia
        dsimp [δ]
        rw [mul_div_assoc', div_lt_one hNR]
        exact_mod_cast h2
      have hriem := sum_odd_multiples_modeWeight_le mode hδ0 hδ1 hK_lt
      have hrew : (∑ m ∈ Finset.range K,
            modeWeight mode (1 - ((2 * m + 1 : ℕ) : ℝ) * ((q ^ 2 : ℕ) : ℝ) / (N : ℝ))) =
          ∑ m ∈ Finset.range K, modeWeight mode (1 - ((2 * m + 1 : ℕ) : ℝ) * δ) := by
        refine Finset.sum_congr rfl fun m _ => by dsimp [δ]; rw [mul_div_assoc']
      have hvol_eq : (1 / modeNormConst mode) / (2 * δ) =
          modeVolumeX mode (N : ℝ) / (2 * (q : ℝ) ^ 2) := by
        unfold modeVolumeX
        dsimp [δ]
        push_cast
        have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_prime.ne_zero
        have hnc : modeNormConst mode ≠ 0 := (modeNormConst_pos mode).ne'
        field_simp [hqR, hNR.ne', hnc]
      rw [hrew] at hstep1
      rw [hvol_eq] at hriem
      exact hstep1.trans (mul_le_mul_of_nonneg_left hriem hlogN_nn)
    · simp only [hq2N, ↓reduceIte]
      have hempty : (sievedPrimesReal N Z).filter (fun p => q ^ 2 ∣ N - p) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        simp only [sievedPrimesReal, Finset.mem_filter, Finset.mem_range] at hp
        have hpos : 0 < N - p := Nat.sub_pos_of_lt hp.1.1
        have hle : q ^ 2 ≤ N - p := Nat.le_of_dvd hpos hp.2
        have hlt : N - p < N := Nat.sub_lt hNpos hp.1.2.1.pos
        lia
      simp [hempty]
  -- Sum `hper_q` over `q ∈ largePrimesReal N T`
  have hsum_q := Finset.sum_le_sum hper_q
  -- Bound the number of `q ∈ largePrimesReal N T` with `q^2 < N` by `Real.sqrt N`
  have hcard_le : (((largePrimesReal N T).filter (fun q => q ^ 2 < N)).card : ℝ) ≤ Real.sqrt (N : ℝ) := by
    have hsub : (largePrimesReal N T).filter (fun q => q ^ 2 < N) ⊆ Finset.range (Nat.sqrt N + 1) := by
      intro q hq
      simp only [Finset.mem_filter, Finset.mem_range] at hq ⊢
      have hsq : q ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by rw [← sq]; exact hq.2.le)
      lia
    -- Even better: `0` is not in the filter (`q` is prime), so subset of `Finset.Icc 1 (Nat.sqrt N)`!
    have hsub1 : (largePrimesReal N T).filter (fun q => q ^ 2 < N) ⊆ Finset.Icc 1 (Nat.sqrt N) := by
      intro q hq
      simp only [largePrimesReal, Finset.mem_filter, Finset.mem_Icc] at hq ⊢
      exact ⟨hq.1.2.1.one_le, Nat.le_sqrt.mpr (by rw [← sq]; exact hq.2.le)⟩
    have hcard_nat : ((largePrimesReal N T).filter (fun q => q ^ 2 < N)).card ≤ Nat.sqrt N := by
      simpa using Finset.card_le_card hsub1
    have hsqrt_le : (Nat.sqrt N : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) hNR.le, sq]
      exact_mod_cast Nat.sqrt_le N
    exact (by exact_mod_cast hcard_nat : (((largePrimesReal N T).filter (fun q => q ^ 2 < N)).card : ℝ) ≤
      (Nat.sqrt N : ℝ)).trans hsqrt_le
  -- Separate the two summands in the RHS of `hsum_q`
  have hrhs_le :
      (∑ q ∈ largePrimesReal N T,
        if q ^ 2 < N then
          Real.log (N : ℝ) * (modeVolumeX mode (N : ℝ) / (2 * (q : ℝ) ^ 2) + modeWeightMax mode)
        else 0) ≤
      (Real.log (N : ℝ) / 2) *
        (∑ q ∈ largePrimesReal N T, (1 : ℝ) / ((q : ℝ) ^ 2)) * modeVolumeX mode (N : ℝ) +
      modeWeightMax mode * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
    have hsplit :
        (∑ q ∈ largePrimesReal N T,
          if q ^ 2 < N then
            Real.log (N : ℝ) * (modeVolumeX mode (N : ℝ) / (2 * (q : ℝ) ^ 2) + modeWeightMax mode)
          else 0) =
        (∑ q ∈ (largePrimesReal N T).filter (fun q => q ^ 2 < N),
          Real.log (N : ℝ) * (modeVolumeX mode (N : ℝ) / (2 * (q : ℝ) ^ 2))) +
        (∑ q ∈ (largePrimesReal N T).filter (fun q => q ^ 2 < N),
          Real.log (N : ℝ) * modeWeightMax mode) := by
      rw [← Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => by ring
    rw [hsplit]
    have hpart1 :
        (∑ q ∈ (largePrimesReal N T).filter (fun q => q ^ 2 < N),
          Real.log (N : ℝ) * (modeVolumeX mode (N : ℝ) / (2 * (q : ℝ) ^ 2))) ≤
        (Real.log (N : ℝ) / 2) *
          (∑ q ∈ largePrimesReal N T, (1 : ℝ) / ((q : ℝ) ^ 2)) * modeVolumeX mode (N : ℝ) := by
      have hfactor : ∀ q : ℕ,
          Real.log (N : ℝ) * (modeVolumeX mode (N : ℝ) / (2 * (q : ℝ) ^ 2)) =
            (Real.log (N : ℝ) / 2 * modeVolumeX mode (N : ℝ)) * ((1 : ℝ) / ((q : ℝ) ^ 2)) := fun q => by
        ring
      rw [Finset.sum_congr rfl (fun q _ => hfactor q), ← Finset.mul_sum]
      have hsub_sum :
          (∑ q ∈ (largePrimesReal N T).filter (fun q => q ^ 2 < N), (1 : ℝ) / ((q : ℝ) ^ 2)) ≤
            ∑ q ∈ largePrimesReal N T, (1 : ℝ) / ((q : ℝ) ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      have hcoeff_nn : 0 ≤ Real.log (N : ℝ) / 2 * modeVolumeX mode (N : ℝ) :=
        mul_nonneg (by linarith) (modeVolumeX_pos mode hNR).le
      calc
        (Real.log (N : ℝ) / 2 * modeVolumeX mode (N : ℝ)) *
            (∑ q ∈ (largePrimesReal N T).filter (fun q => q ^ 2 < N), (1 : ℝ) / ((q : ℝ) ^ 2))
            ≤ (Real.log (N : ℝ) / 2 * modeVolumeX mode (N : ℝ)) *
                (∑ q ∈ largePrimesReal N T, (1 : ℝ) / ((q : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_left hsub_sum hcoeff_nn
        _ = (Real.log (N : ℝ) / 2) *
              (∑ q ∈ largePrimesReal N T, (1 : ℝ) / ((q : ℝ) ^ 2)) * modeVolumeX mode (N : ℝ) := by ring
    have hpart2 :
        (∑ q ∈ (largePrimesReal N T).filter (fun q => q ^ 2 < N),
          Real.log (N : ℝ) * modeWeightMax mode) ≤
        modeWeightMax mode * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcoeff_nn : 0 ≤ Real.log (N : ℝ) * modeWeightMax mode :=
        mul_nonneg hlogN_nn (modeWeightMax_pos mode).le
      calc
        (((largePrimesReal N T).filter (fun q => q ^ 2 < N)).card : ℝ) *
            (Real.log (N : ℝ) * modeWeightMax mode)
            ≤ Real.sqrt (N : ℝ) * (Real.log (N : ℝ) * modeWeightMax mode) :=
              mul_le_mul_of_nonneg_right hcard_le hcoeff_nn
        _ = modeWeightMax mode * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by ring
    linarith
  exact hsum_q.trans hrhs_le

/-! ### Unconditional Von Mangoldt vs Prime-Shift & Endpoint Discrepancy Bounds -/

/-- Sieved Von Mangoldt sum over `n < N` whose shift `N - n` avoids all primes `≤ Z` coprime to `N`. -/
def sievedVonMangoldt (mode : WeightMode) (N : ℕ) (Z : ℝ) : ℝ :=
  ∑ n ∈ (Finset.range N).filter (fun n => ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n),
    vonMangoldtWeight mode N n

/-- Sieved Von Mangoldt sum restricted to `q₀ ∣ N - n`. -/
def sievedVonMangoldtDvd (mode : WeightMode) (N : ℕ) (Z : ℝ) (q₀ : ℕ) : ℝ :=
  ∑ n ∈ (Finset.range N).filter (fun n =>
      q₀ ∣ N - n ∧ ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n),
    vonMangoldtWeight mode N n

/-- Passing from `sievedPrimesReal` to `sievedVonMangoldtDvd` only increases any upper sum (zero error!). -/
theorem sum_sievedPrimes_dvd_le_vonMangoldt (mode : WeightMode) {N : ℕ} {Z : ℝ} (q₀ : ℕ) :
    (∑ p ∈ (sievedPrimesReal N Z).filter (fun p => q₀ ∣ N - p), primeShiftWeight mode N p) ≤
      sievedVonMangoldtDvd mode N Z q₀ := by
  unfold sievedVonMangoldtDvd
  have heq :
      (∑ p ∈ (sievedPrimesReal N Z).filter (fun p => q₀ ∣ N - p), primeShiftWeight mode N p) =
        ∑ p ∈ (sievedPrimesReal N Z).filter (fun p => q₀ ∣ N - p), vonMangoldtWeight mode N p := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_prime : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
    exact (vonMangoldtWeight_eq_primeShiftWeight mode hp_prime).symm
  rw [heq]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro p hp
    simp only [sievedPrimesReal, Finset.mem_filter, Finset.mem_range] at hp ⊢
    exact ⟨hp.1.1, hp.2, fun r hr _ hrZ => hp.1.2.2.2 r hr hrZ⟩
  · intro n hn _
    exact vonMangoldtWeight_nonneg mode (Finset.mem_range.mp (Finset.mem_filter.mp hn).1).le

/-- Prime divisors of `N`: `∑_{p ∣ N, p prime} log p ≤ log N`. -/
private theorem sum_log_prime_divisors_le {N : ℕ} (hN : 0 < N) :
    ∑ p ∈ (Finset.range N).filter (fun p => p.Prime ∧ p ∣ N), Real.log (p : ℝ) ≤ Real.log (N : ℝ) := by
  set S := (Finset.range N).filter (fun p => p.Prime ∧ p ∣ N)
  have hprod_dvd : (∏ p ∈ S, p) ∣ N := by
    refine Finset.prod_primes_dvd N (fun p hp => (Finset.mem_filter.mp hp).2.1.prime)
      (fun p hp => (Finset.mem_filter.mp hp).2.2)
  have hprod_pos : 0 < ∏ p ∈ S, p :=
    Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.1.pos
  have hprod_le : ∏ p ∈ S, p ≤ N := Nat.le_of_dvd hN hprod_dvd
  have hlog_prod : ∑ p ∈ S, Real.log (p : ℝ) = Real.log ((∏ p ∈ S, p : ℕ) : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod fun p hp => Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.1.ne_zero]
  rw [hlog_prod]
  exact Real.log_le_log (Nat.cast_pos.mpr hprod_pos) (by exact_mod_cast hprod_le)

private theorem minFac_prime_pow {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    (p ^ k).minFac = p := by
  have hne1 : p ^ k ≠ 1 := by
    intro h
    have := Nat.one_lt_pow hk hp.one_lt
    lia
  have hmf_p : (p ^ k).minFac.Prime := Nat.minFac_prime hne1
  have hmf_dvd : (p ^ k).minFac ∣ p ^ k := Nat.minFac_dvd (p ^ k)
  have hmf_dvd_p : (p ^ k).minFac ∣ p := hmf_p.dvd_of_dvd_pow hmf_dvd
  exact (Nat.prime_dvd_prime_iff_eq hmf_p hp).mp hmf_dvd_p

/-- Proper prime powers `< N` (`n = p^k, k ≥ 2`) satisfy `∑ Λ(n) ≤ √N * log N`. -/
private theorem sum_vonMangoldt_proper_powers_le {N : ℕ} (hN : 2 ≤ N) :
    ∑ n ∈ (Finset.range N).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n ≤
      Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
  have hNpos : 0 < N := by lia
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by lia : 1 ≤ N))
  -- Every `n ∈ range N` with `¬ n.Prime` and `Λ(n) ≠ 0` is `n = p^k` with `p.Prime`, `2 ≤ k`, `p ≤ √N`!
  set P := (Finset.Icc 1 (Nat.sqrt N)).filter Nat.Prime
  set B := (Finset.range N).filter (fun n => ¬ n.Prime ∧ IsPrimePow n)
  have hsub_nonzero :
      ∑ n ∈ (Finset.range N).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n =
        ∑ n ∈ B, ArithmeticFunction.vonMangoldt n := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro n hn
      simp only [B, Finset.mem_filter] at hn ⊢
      exact ⟨hn.1, hn.2.1⟩
    · intro n hn hnotB
      simp only [Finset.mem_filter] at hn
      simp only [B, Finset.mem_filter, not_and] at hnotB
      have hnotpp : ¬ IsPrimePow n := hnotB hn.1 hn.2
      exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnotpp
  rw [hsub_nonzero]
  -- Group `n ∈ B` by its unique prime base `n.minFac ∈ P`!
  have hfiber_mem : ∀ n ∈ B, n.minFac ∈ P := fun n hn => by
    simp only [B, Finset.mem_filter, Finset.mem_range] at hn
    rcases hn.2.2 with ⟨p, k, hp, hk, hpk⟩
    have hp_nat : p.Prime := Nat.prime_iff.mpr hp
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by lia
      subst hk1
      rw [pow_one] at hpk
      exact hn.2.1 (hpk ▸ hp_nat)
    have hmf : n.minFac = p := by
      rw [← hpk]
      exact minFac_prime_pow hp_nat (by lia)
    rw [hmf]
    simp only [P, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hp_nat.one_le, Nat.le_sqrt.mpr ?_⟩, hp_nat⟩
    have hsq : p * p ≤ p ^ k := by
      rw [← sq]
      exact Nat.pow_le_pow_right hp_nat.pos hk2
    rw [hpk] at hsq
    exact hsq.trans hn.1.le
  rw [← Finset.sum_fiberwise_of_maps_to hfiber_mem]
  have hper_p : ∀ p ∈ P,
      (∑ n ∈ B.filter (fun n => n.minFac = p), ArithmeticFunction.vonMangoldt n) ≤ Real.log (N : ℝ) := by
    intro p hp
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    set Fp := B.filter (fun n => n.minFac = p)
    have hterm : ∀ n ∈ Fp, ArithmeticFunction.vonMangoldt n = Real.log (p : ℝ) := fun n hn => by
      simp only [Fp, B, Finset.mem_filter] at hn
      simp only [ArithmeticFunction.vonMangoldt_apply, hn.1.2.2, ↓reduceIte, hn.2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    by_cases hcard0 : Fp.card = 0
    · simp [hcard0, hlogN_nn]
    · have hpow_le : p ^ Fp.card ≤ N := by
        have hks : ∀ n ∈ Fp, 2 ≤ n.factorization p ∧ p ^ (n.factorization p) = n := fun n hn => by
          simp only [Fp, B, Finset.mem_filter] at hn
          rcases hn.1.2.2 with ⟨q, k, hq, hk, hqk⟩
          have hq_nat : q.Prime := Nat.prime_iff.mpr hq
          have hk2 : 2 ≤ k := by
            by_contra hlt
            have hk1 : k = 1 := by lia
            subst hk1
            rw [pow_one] at hqk
            exact hn.1.2.1 (hqk ▸ hq_nat)
          have hmf : n.minFac = q := by rw [← hqk]; exact minFac_prime_pow hq_nat (by lia)
          have hqp : q = p := hmf.symm.trans hn.2
          subst hqp
          have hfac : n.factorization q = k := by
            rw [← hqk, Nat.Prime.factorization_pow hq_nat, Finsupp.single_eq_same]
          rw [hfac]
          exact ⟨hk2, hqk⟩
        let f : ℕ → ℕ := fun n => n.factorization p
        have hf_inj : Set.InjOn f (Fp : Set ℕ) := fun n₁ hn₁ n₂ hn₂ heq => by
          rw [← (hks n₁ hn₁).2, ← (hks n₂ hn₂).2]
          exact congrArg (p ^ ·) heq
        have hne : (Fp.image f).Nonempty := (Finset.card_pos.mp (Nat.pos_of_ne_zero hcard0)).image f
        set kmax := (Fp.image f).max' hne
        have hkmax_mem : kmax ∈ Fp.image f := Finset.max'_mem _ hne
        rcases Finset.mem_image.mp hkmax_mem with ⟨n₀, hn₀, hn₀_eq⟩
        have hsub_Icc : Fp.image f ⊆ Finset.Icc 2 kmax := by
          intro k hk
          rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
          exact Finset.mem_Icc.mpr ⟨(hks n hn).1, Finset.le_max' _ _ hk⟩
        have hcard_le_kmax : Fp.card ≤ kmax := by
          have h1 : Fp.card = (Fp.image f).card := (Finset.card_image_of_injOn hf_inj).symm
          have h2 : (Fp.image f).card ≤ (Finset.Icc 2 kmax).card := Finset.card_le_card hsub_Icc
          simp only [Nat.card_Icc] at h2
          lia
        have hn₀_lt : n₀ < N := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn₀).1).1
        calc
          p ^ Fp.card ≤ p ^ kmax := Nat.pow_le_pow_right hp_prime.pos hcard_le_kmax
          _ = p ^ (f n₀) := by rw [hn₀_eq]
          _ = n₀ := (hks n₀ hn₀).2
          _ ≤ N := hn₀_lt.le
      have hlog_pow : (Fp.card : ℝ) * Real.log (p : ℝ) = Real.log ((p ^ Fp.card : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Real.log_pow]
      rw [hlog_pow]
      exact Real.log_le_log (Nat.cast_pos.mpr (pow_pos hp_prime.pos _)) (by exact_mod_cast hpow_le)
  calc
    ∑ p ∈ P, ∑ n ∈ B.filter (fun n => n.minFac = p), ArithmeticFunction.vonMangoldt n
        ≤ ∑ _p ∈ P, Real.log (N : ℝ) := Finset.sum_le_sum hper_p
    _ = (P.card : ℝ) * Real.log (N : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
      have hP_le : (P.card : ℝ) ≤ Real.sqrt (N : ℝ) := by
        have h1 : P.card ≤ Nat.sqrt N := by
          simpa using Finset.card_le_card (Finset.filter_subset Nat.Prime (Finset.Icc 1 (Nat.sqrt N)))
        have h2 : (Nat.sqrt N : ℝ) ≤ Real.sqrt (N : ℝ) := by
          rw [Real.le_sqrt (Nat.cast_nonneg _) hNR.le, sq]
          exact_mod_cast Nat.sqrt_le N
        exact (by exact_mod_cast h1 : (P.card : ℝ) ≤ (Nat.sqrt N : ℝ)).trans h2
      exact mul_le_mul_of_nonneg_right hP_le hlogN_nn

/-- **Von Mangoldt vs Sieved Prime-Shift Discrepancy**:
    `sievedVonMangoldt mode N Z - ∑ p ∈ sievedPrimesReal N Z, primeShiftWeight mode N p ≤ modeWeightMax mode * (√N + 1) * log N`. -/
theorem vonMangoldt_sub_sievedPrimes_le (mode : WeightMode) {N : ℕ} (hN : 2 ≤ N) {Z : ℝ} :
    sievedVonMangoldt mode N Z -
      (∑ p ∈ sievedPrimesReal N Z, primeShiftWeight mode N p) ≤
      modeWeightMax mode * (Real.sqrt (N : ℝ) + 1) * Real.log (N : ℝ) := by
  set S_vm := (Finset.range N).filter (fun n => ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n)
  set S_pr := sievedPrimesReal N Z
  have hsub : S_pr ⊆ S_vm := by
    intro p hp
    simp only [S_pr, sievedPrimesReal, S_vm, Finset.mem_filter, Finset.mem_range] at hp ⊢
    exact ⟨hp.1, fun r hr _ hrZ => hp.2.2.2 r hr hrZ⟩
  have hpr_eq : ∑ p ∈ S_pr, primeShiftWeight mode N p = ∑ p ∈ S_pr, vonMangoldtWeight mode N p :=
    Finset.sum_congr rfl fun p hp =>
      (vonMangoldtWeight_eq_primeShiftWeight mode (Finset.mem_filter.mp hp).2.1).symm
  unfold sievedVonMangoldt
  change (∑ n ∈ S_vm, vonMangoldtWeight mode N n) - (∑ p ∈ S_pr, primeShiftWeight mode N p) ≤ _
  rw [hpr_eq, ← Finset.sum_sdiff hsub]
  simp only [add_sub_cancel_right]
  -- Every `n ∈ S_vm \ S_pr` is either `¬ n.Prime` OR `n.Prime ∧ n ∣ N`!
  have hdiff_sub : S_vm \ S_pr ⊆
      (Finset.range N).filter (fun n => ¬ n.Prime) ∪
      (Finset.range N).filter (fun n => n.Prime ∧ n ∣ N) := by
    intro n hn
    rcases Finset.mem_sdiff.mp hn with ⟨hnvm, hnnot⟩
    simp only [S_vm, Finset.mem_filter, Finset.mem_range] at hnvm
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    by_cases hnp : n.Prime
    · right
      refine ⟨hnvm.1, hnp, ?_⟩
      by_contra hndvd
      apply hnnot
      simp only [S_pr, sievedPrimesReal, Finset.mem_filter, Finset.mem_range]
      refine ⟨hnvm.1, hnp, hndvd, fun r hr hrZ hrdvd => ?_⟩
      have hrN : ¬ r ∣ N := not_dvd_of_dvd_sub_ob hnvm.1 hnp hndvd hr hrdvd
      exact hnvm.2 r hr hrN hrZ hrdvd
    · left; exact ⟨hnvm.1, hnp⟩
  have hdisj : Disjoint
      ((Finset.range N).filter (fun n => ¬ n.Prime))
      ((Finset.range N).filter (fun n => n.Prime ∧ n ∣ N)) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2.1
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by lia)
  have hvw_le : ∀ n ∈ Finset.range N,
      vonMangoldtWeight mode N n ≤ modeWeightMax mode * ArithmeticFunction.vonMangoldt n := fun n hn => by
    have hnN : n ≤ N := (Finset.mem_range.mp hn).le
    have hw : modeWeight mode ((n : ℝ) / (N : ℝ)) ≤ modeWeightMax mode :=
      modeWeight_le_max mode (div_nonneg (Nat.cast_nonneg n) hNR.le)
        ((div_le_one hNR).mpr (by exact_mod_cast hnN))
    unfold vonMangoldtWeight
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hw ArithmeticFunction.vonMangoldt_nonneg
  calc
    ∑ n ∈ S_vm \ S_pr, vonMangoldtWeight mode N n
        ≤ ∑ n ∈ (Finset.range N).filter (fun n => ¬ n.Prime) ∪
            (Finset.range N).filter (fun n => n.Prime ∧ n ∣ N), vonMangoldtWeight mode N n :=
          Finset.sum_le_sum_of_subset_of_nonneg hdiff_sub fun n hn _ => by
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range] at hn
            rcases hn with h | h <;> exact vonMangoldtWeight_nonneg mode h.1.le
    _ = (∑ n ∈ (Finset.range N).filter (fun n => ¬ n.Prime), vonMangoldtWeight mode N n) +
        (∑ n ∈ (Finset.range N).filter (fun n => n.Prime ∧ n ∣ N), vonMangoldtWeight mode N n) :=
          Finset.sum_union hdisj
    _ ≤ (∑ n ∈ (Finset.range N).filter (fun n => ¬ n.Prime),
          modeWeightMax mode * ArithmeticFunction.vonMangoldt n) +
        (∑ n ∈ (Finset.range N).filter (fun n => n.Prime ∧ n ∣ N),
          modeWeightMax mode * Real.log (n : ℝ)) := by
          apply add_le_add
          · exact Finset.sum_le_sum fun n hn => hvw_le n (Finset.mem_filter.mp hn).1
          · refine Finset.sum_le_sum fun n hn => ?_
            have hnp : n.Prime := (Finset.mem_filter.mp hn).2.1
            have h1 := hvw_le n (Finset.mem_filter.mp hn).1
            rwa [ArithmeticFunction.vonMangoldt_apply_prime hnp] at h1
    _ = modeWeightMax mode *
          ((∑ n ∈ (Finset.range N).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n) +
           (∑ n ∈ (Finset.range N).filter (fun n => n.Prime ∧ n ∣ N), Real.log (n : ℝ))) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, mul_add]
    _ ≤ modeWeightMax mode * (Real.sqrt (N : ℝ) * Real.log (N : ℝ) + Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (sum_vonMangoldt_proper_powers_le hN) (sum_log_prime_divisors_le (by lia)))
            (modeWeightMax_pos mode).le
    _ = modeWeightMax mode * (Real.sqrt (N : ℝ) + 1) * Real.log (N : ℝ) := by ring

/-- Antitonicity of `x ↦ x * exp(-x / 2)` on `[2, ∞)`. -/
private theorem mul_exp_neg_half_antitone {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    y * Real.exp (-y / 2) ≤ x * Real.exp (-x / 2) := by
  have hanti : AntitoneOn (fun t : ℝ => t * Real.exp (-t / 2)) (Set.Ici 2) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 2) ?_ ?_ ?_
    · exact (continuous_id.mul (Real.continuous_exp.comp (continuous_id.neg.div_const 2))).continuousOn
    · intro t _
      exact (differentiableAt_id.mul
        ((differentiableAt_id.neg.div_const 2).exp)).differentiableWithinAt
    · intro t ht
      have ht2 : (2 : ℝ) ≤ t := by
        rw [interior_Ici] at ht
        exact le_of_lt ht
      have hd : HasDerivAt (fun u : ℝ => u * Real.exp (-u / 2))
          ((1 - t / 2) * Real.exp (-t / 2)) t := by
        have h1 : HasDerivAt (fun u : ℝ => -u / 2) (-1 / 2) t := by
          simpa using (hasDerivAt_id t).neg.div_const 2
        have h2 := (hasDerivAt_id t).mul h1.exp
        refine h2.congr_deriv ?_
        dsimp
        ring
      rw [hd.deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
  exact hanti hx (hx.trans hxy) hxy

/-- **Exact Endpoint Discrepancy Bridge (`endpoint_discrepancy_le`)**:
    For `42.83 ≤ a ≤ Real.log N`, `0 < v ≤ VNz`, the combined Von Mangoldt discrepancy
    (`(√N + 1) * log N`), square-tail boundary (`√N * log N`), and `p = N - 1` term (`log N`)
    satisfies:
    `modeWeightMax mode * (2 * √N + 2) * log N ≤ (3 * modeWeightMax mode * modeNormConst mode * a / v * exp(-a/2)) * (X(mode, N) * VNz)`. -/
theorem endpoint_discrepancy_le (mode : WeightMode) {N : ℕ} {a v VNz : ℝ}
    (ha42 : (4283 / 100 : ℝ) ≤ a) (hlo : a ≤ Real.log (N : ℝ))
    (hv_pos : 0 < v) (hv_le : v ≤ VNz) :
    modeWeightMax mode * (2 * Real.sqrt (N : ℝ) + 2) * Real.log (N : ℝ) ≤
      ((3 * modeWeightMax mode * modeNormConst mode * a / v) * Real.exp (-a / 2)) *
        (modeVolumeX mode (N : ℝ) * VNz) := by
  have ha_pos : 0 < a := by linarith
  have hlogN_ge42 : (42 : ℝ) ≤ Real.log (N : ℝ) := by linarith
  have hN_ge_exp42 : Real.exp 42 ≤ (N : ℝ) := by
    by_cases hN0 : N = 0
    · subst hN0; simp at hlogN_ge42; linarith
    · exact (Real.le_log_iff_exp_le (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0))).mp hlogN_ge42
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hN_ge_pow : (2 : ℝ) ^ 42 ≤ (N : ℝ) := by
    calc
      (2 : ℝ) ^ 42 ≤ (Real.exp 1) ^ 42 := pow_le_pow_left₀ (by norm_num) hexp1 42
      _ = Real.exp 42 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ (N : ℝ) := hN_ge_exp42
  have hNR_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by norm_num) hN_ge_pow
  have hsqrt_ge2 : (2 : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hNR_pos.le]
    linarith [show (4 : ℝ) ≤ (2 : ℝ) ^ 42 by norm_num]
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := by linarith
  have h2to3 : 2 * Real.sqrt (N : ℝ) + 2 ≤ 3 * Real.sqrt (N : ℝ) := by linarith
  have hsqrt_eq : Real.sqrt (N : ℝ) = (N : ℝ) * Real.exp (-Real.log (N : ℝ) / 2) := by
    have hexp_half : Real.exp (Real.log (N : ℝ) / 2) = Real.sqrt (N : ℝ) := by
      have hsq : Real.exp (Real.log (N : ℝ) / 2) ^ 2 = (N : ℝ) := by
        rw [← Real.exp_nat_mul]
        have h2 : ((2 : ℕ) : ℝ) * (Real.log (N : ℝ) / 2) = Real.log (N : ℝ) := by push_cast; ring
        rw [h2, Real.exp_log hNR_pos]
      conv_rhs => rw [← hsq]
      rw [Real.sqrt_sq (Real.exp_pos _).le]
    have hneg : Real.exp (-Real.log (N : ℝ) / 2) = (Real.sqrt (N : ℝ))⁻¹ := by
      rw [show -Real.log (N : ℝ) / 2 = -(Real.log (N : ℝ) / 2) by ring, Real.exp_neg, hexp_half]
    rw [hneg]
    have hsq_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNR_pos
    have hmul : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNR_pos.le
    field_simp [hsq_pos.ne']
    linarith
  have hanti := mul_exp_neg_half_antitone (by linarith : (2 : ℝ) ≤ a) hlo
  have hsqrt_log : Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤ (N : ℝ) * (a * Real.exp (-a / 2)) := by
    rw [hsqrt_eq]
    calc
      (N : ℝ) * Real.exp (-Real.log (N : ℝ) / 2) * Real.log (N : ℝ)
          = (N : ℝ) * (Real.log (N : ℝ) * Real.exp (-Real.log (N : ℝ) / 2)) := by ring
      _ ≤ (N : ℝ) * (a * Real.exp (-a / 2)) := mul_le_mul_of_nonneg_left hanti hNR_pos.le
  have hnc_pos := modeNormConst_pos mode
  have hM_pos := modeWeightMax_pos mode
  have hVN_ratio : 1 ≤ VNz / v := (one_le_div hv_pos).mpr hv_le
  calc
    modeWeightMax mode * (2 * Real.sqrt (N : ℝ) + 2) * Real.log (N : ℝ)
        ≤ modeWeightMax mode * (3 * Real.sqrt (N : ℝ)) * Real.log (N : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ hlogN_nn
          exact mul_le_mul_of_nonneg_left h2to3 hM_pos.le
    _ = 3 * modeWeightMax mode * (Real.sqrt (N : ℝ) * Real.log (N : ℝ)) := by ring
    _ ≤ 3 * modeWeightMax mode * ((N : ℝ) * (a * Real.exp (-a / 2))) :=
          mul_le_mul_of_nonneg_left hsqrt_log (by positivity)
    _ = 3 * modeWeightMax mode * (N : ℝ) * (a * Real.exp (-a / 2)) * 1 := by ring
    _ ≤ 3 * modeWeightMax mode * (N : ℝ) * (a * Real.exp (-a / 2)) * (VNz / v) :=
          mul_le_mul_of_nonneg_left hVN_ratio (by positivity)
    _ = ((3 * modeWeightMax mode * modeNormConst mode * a / v) * Real.exp (-a / 2)) *
          (modeVolumeX mode (N : ℝ) * VNz) := by
          unfold modeVolumeX; field_simp [hv_pos.ne', hnc_pos.ne']

/-! ## Section 4: Exact Divisor-Sum Sieve Bridges (`RosserBinDP`, `OddStoppingTree`, `FoldedHead`) -/

/-- Exact local sieve survival product `V_N(Z) = ∏_{p ≤ Z, p prime, p ∤ N} (1 - 1 / (p - 1))`. -/
def sieveVolume (N : ℕ) (Z : ℝ) : ℝ :=
  ∏ p ∈ (Finset.range (Nat.floor Z + 1)).filter (fun p => p.Prime ∧ ¬ p ∣ N),
    (1 - (1 : ℝ) / ((p : ℝ) - 1))

theorem sieveVolume_pos_of_even {N : ℕ} (heven : Even N) (Z : ℝ) : 0 < sieveVolume N Z := by
  unfold sieveVolume
  refine Finset.prod_pos fun p hp => ?_
  simp only [Finset.mem_filter] at hp
  have hp_ne2 : p ≠ 2 := fun h2 => hp.2.2 (h2 ▸ even_iff_two_dvd.mp heven)
  have hp3 : 3 ≤ p := by
    have := hp.2.1.two_le; lia
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hden : (2 : ℝ) ≤ (p : ℝ) - 1 := by linarith
  have hinv : (1 : ℝ) / ((p : ℝ) - 1) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hden
  linarith

/-! ### Part 4A: `RosserBinDP` Exact Divisor-Sum & Expectation Identity -/

/-- Linear Rosser divisor functional evaluating `∑_d λ^±(d) * f(d)` directly on a cost-ordered
    prime list `primes : List (ℕ × ℕ)`. -/
def rosserDivisorSum (f : ℕ → ℝ) : Bool → ℕ → List (ℕ × ℕ) → ℝ
  | _, _, [] => f 1
  | false, cap, (p, cost) :: rest =>
    rosserDivisorSum f false cap rest -
      if cost ≤ cap ∧ 3 * cost < cap then
        rosserDivisorSum (fun d => f (p * d)) true (cap - cost) rest
      else 0
  | true, cap, (p, cost) :: rest =>
    rosserDivisorSum f true cap rest -
      if cost ≤ cap then
        rosserDivisorSum (fun d => f (p * d)) false (cap - cost) rest
      else 0

/-- Exact number of divisor terms in the support of `rosserDivisorSum`. -/
def rosserSupportCount : Bool → ℕ → List (ℕ × ℕ) → ℕ
  | _, _, [] => 1
  | false, cap, (_, cost) :: rest =>
    rosserSupportCount false cap rest +
      if cost ≤ cap ∧ 3 * cost < cap then rosserSupportCount true (cap - cost) rest else 0
  | true, cap, (_, cost) :: rest =>
    rosserSupportCount true cap rest +
      if cost ≤ cap then rosserSupportCount false (cap - cost) rest else 0

theorem rosserDivisorSum_zero (side : Bool) (cap : ℕ) (primes : List (ℕ × ℕ)) :
    rosserDivisorSum (fun _ => 0) side cap primes = 0 := by
  induction primes generalizing side cap with
  | nil => simp [rosserDivisorSum]
  | cons hd rest ih =>
    rcases hd with ⟨p, cost⟩
    cases side <;> simp [rosserDivisorSum, ih]

theorem rosserDivisorSum_add (f₁ f₂ : ℕ → ℝ) (side : Bool) (cap : ℕ) (primes : List (ℕ × ℕ)) :
    rosserDivisorSum (fun d => f₁ d + f₂ d) side cap primes =
      rosserDivisorSum f₁ side cap primes + rosserDivisorSum f₂ side cap primes := by
  induction primes generalizing f₁ f₂ side cap with
  | nil => simp [rosserDivisorSum]
  | cons hd rest ih =>
    rcases hd with ⟨p, cost⟩
    cases side <;> simp only [rosserDivisorSum] <;> split_ifs <;>
      simp only [ih, sub_zero] <;> ring

theorem rosserDivisorSum_const_mul (c : ℝ) (f : ℕ → ℝ) (side : Bool) (cap : ℕ)
    (primes : List (ℕ × ℕ)) :
    rosserDivisorSum (fun d => c * f d) side cap primes =
      c * rosserDivisorSum f side cap primes := by
  induction primes generalizing f side cap with
  | nil => simp [rosserDivisorSum]
  | cons hd rest ih =>
    rcases hd with ⟨p, cost⟩
    cases side <;> simp only [rosserDivisorSum] <;> split_ifs <;>
      simp only [ih, sub_zero, mul_sub]

theorem rosserDivisorSum_finset_sum {ι : Type*} (s : Finset ι) (F : ι → ℕ → ℝ)
    (side : Bool) (cap : ℕ) (primes : List (ℕ × ℕ)) :
    rosserDivisorSum (fun d => ∑ x ∈ s, F x d) side cap primes =
      ∑ x ∈ s, rosserDivisorSum (F x) side cap primes := by
  induction s using Finset.induction_on with
  | empty => simp [rosserDivisorSum_zero]
  | @insert a s ha ih =>
    have heq : (fun d => ∑ x ∈ insert a s, F x d) = fun d => F a d + ∑ x ∈ s, F x d := by
      ext d; exact Finset.sum_insert ha
    rw [heq, rosserDivisorSum_add, ih, Finset.sum_insert ha]

/-- **Exact Pointwise Rosser Evaluation Identity**:
    On a list of distinct primes `primes`, evaluating `rosserDivisorSum` at `d ↦ if base * d ∣ m then 1 else 0`
    (with `base ∣ m` and `base` coprime to every prime in `primes`) equals `rosserWeight side cap primes S`! -/
theorem rosserDivisorSum_eval_eq_rosserWeight (primes : List (ℕ × ℕ))
    (hprimes : ∀ q ∈ primes, q.1.Prime) (hnodup : (primes.map Prod.fst).Nodup)
    (m : ℕ) (S : Finset ℕ) (hS : ∀ q ∈ primes, q.1 ∈ S ↔ q.1 ∣ m) :
    ∀ (side : Bool) (cap base : ℕ),
      base ∣ m → (∀ q ∈ primes, Nat.Coprime q.1 base) →
      rosserDivisorSum (fun d => if base * d ∣ m then (1 : ℝ) else 0) side cap primes =
        (rosserWeight side cap primes S : ℝ) := by
  induction primes with
  | nil =>
    intro side cap base hbase _
    simp [rosserDivisorSum, rosserWeight, hbase]
  | cons hd rest ih =>
    rcases hd with ⟨p, cost⟩
    simp only [List.map_cons, List.nodup_cons] at hnodup
    have hp_prime : p.Prime := hprimes (p, cost) (by simp)
    have hrest_primes : ∀ q ∈ rest, q.1.Prime := fun q hq => hprimes q (List.mem_cons_of_mem _ hq)
    have hrest_S : ∀ q ∈ rest, q.1 ∈ S ↔ q.1 ∣ m := fun q hq => hS q (List.mem_cons_of_mem _ hq)
    have ih_rest := ih hrest_primes hnodup.2 hrest_S
    intro side cap base hbase hcop
    have hcop_p : Nat.Coprime p base := hcop (p, cost) (by simp)
    have hcop_rest : ∀ q ∈ rest, Nat.Coprime q.1 base := fun q hq => hcop q (List.mem_cons_of_mem _ hq)
    have hcop_rest_p : ∀ q ∈ rest, Nat.Coprime q.1 (base * p) := fun q hq => by
      have hqp_ne : q.1 ≠ p := fun heq => hnodup.1 (heq ▸ List.mem_map.mpr ⟨q, hq, rfl⟩)
      exact (hcop_rest q hq).mul_right ((hrest_primes q hq).coprime_iff_not_dvd.mpr fun hdvd =>
        hqp_ne ((Nat.prime_dvd_prime_iff_eq (hrest_primes q hq) hp_prime).mp hdvd))
    have hrew : (fun d => if base * (p * d) ∣ m then (1 : ℝ) else 0) =
        fun d => if (base * p) * d ∣ m then (1 : ℝ) else 0 := by
      ext d; rw [mul_assoc]
    have hp_mem : p ∈ S ↔ p ∣ m := hS (p, cost) (by simp)
    cases side with
    | false =>
      simp only [rosserDivisorSum, rosserWeight]
      rw [ih_rest false cap base hbase hcop_rest]
      by_cases hpS : p ∈ S
      · have hp_dvd : p ∣ m := hp_mem.mp hpS
        have hbp_dvd : base * p ∣ m := hcop_p.symm.mul_dvd_of_dvd_of_dvd hbase hp_dvd
        simp only [hpS, ↓reduceIte]
        split_ifs with hcond
        · rw [hrew, ih_rest true (cap - cost) (base * p) hbp_dvd hcop_rest_p]
          push_cast; ring
        · simp
      · have hp_ndvd : ¬ p ∣ m := fun hd => hpS (hp_mem.mpr hd)
        have hzero_fn : (fun d => if base * (p * d) ∣ m then (1 : ℝ) else 0) = fun _ => 0 := by
          ext d
          have hnd : ¬ base * (p * d) ∣ m := fun hdvd =>
            hp_ndvd (dvd_trans ⟨base * d, by ring⟩ hdvd)
          simp [hnd]
        simp only [hpS, ↓reduceIte]
        split_ifs
        · rw [hzero_fn, rosserDivisorSum_zero, sub_zero]
        · simp
    | true =>
      simp only [rosserDivisorSum, rosserWeight]
      rw [ih_rest true cap base hbase hcop_rest]
      by_cases hpS : p ∈ S
      · have hp_dvd : p ∣ m := hp_mem.mp hpS
        have hbp_dvd : base * p ∣ m := hcop_p.symm.mul_dvd_of_dvd_of_dvd hbase hp_dvd
        simp only [hpS, ↓reduceIte]
        split_ifs with hcond
        · rw [hrew, ih_rest false (cap - cost) (base * p) hbp_dvd hcop_rest_p]
          push_cast; ring
        · simp
      · have hp_ndvd : ¬ p ∣ m := fun hd => hpS (hp_mem.mpr hd)
        have hzero_fn : (fun d => if base * (p * d) ∣ m then (1 : ℝ) else 0) = fun _ => 0 := by
          ext d
          have hnd : ¬ base * (p * d) ∣ m := fun hdvd =>
            hp_ndvd (dvd_trans ⟨base * d, by ring⟩ hdvd)
          simp [hnd]
        simp only [hpS, ↓reduceIte]
        split_ifs
        · rw [hzero_fn, rosserDivisorSum_zero, sub_zero]
        · simp

private theorem coprime_prime_list_prod {p : ℕ} (hp : p.Prime) :
    ∀ {xs : List ℕ}, (∀ q ∈ xs, q.Prime) → p ∉ xs → Nat.Coprime p xs.prod
  | [], _, _ => Nat.coprime_one_right p
  | q :: rest, hq, hnot => by
    simp only [List.mem_cons, not_or] at hnot
    simp only [List.prod_cons]
    have hqp : q.Prime := hq q (by simp)
    have h1 : Nat.Coprime p q :=
      hp.coprime_iff_not_dvd.mpr fun hdvd =>
        hnot.1 ((Nat.prime_dvd_prime_iff_eq hp hqp).mp hdvd)
    exact h1.mul_right (coprime_prime_list_prod hp (fun r hr => hq r (List.mem_cons_of_mem _ hr)) hnot.2)

/-- `rosserDivisorSum` depends only on the values of `f` on squarefree divisors of `(primes.map Prod.fst).prod`. -/
theorem rosserDivisorSum_congr {f₁ f₂ : ℕ → ℝ} (primes : List (ℕ × ℕ))
    (hcongr : ∀ d : ℕ, d ∣ (primes.map Prod.fst).prod → f₁ d = f₂ d) :
    ∀ (side : Bool) (cap : ℕ),
      rosserDivisorSum f₁ side cap primes = rosserDivisorSum f₂ side cap primes := by
  induction primes generalizing f₁ f₂ with
  | nil =>
    intro side cap
    simp only [rosserDivisorSum]
    exact hcongr 1 (dvd_refl 1)
  | cons hd rest ih =>
    rcases hd with ⟨p, cost⟩
    intro side cap
    have hrest : ∀ d : ℕ, d ∣ (rest.map Prod.fst).prod → f₁ d = f₂ d := fun d hd =>
      hcongr d (dvd_trans hd (dvd_mul_left _ p))
    have hmul : ∀ d : ℕ, d ∣ (rest.map Prod.fst).prod → f₁ (p * d) = f₂ (p * d) := fun d hd =>
      hcongr (p * d) (by simpa [List.map_cons, List.prod_cons] using mul_dvd_mul_left p hd)
    cases side <;> simp only [rosserDivisorSum] <;> split_ifs
    · rw [ih hrest, ih hmul]
    · rw [ih hrest]
    · rw [ih hrest, ih hmul]
    · rw [ih hrest]

/-- **Exact Rosser Expectation Identity**:
    On any cost-nonincreasing list `primes` of distinct primes with local density `g p ∈ [0, 1)`,
    evaluating `rosserDivisorSum` on a multiplicative function `h` (`h(q * d) = g q * h d` whenever
    `Nat.Coprime q d`) yields:
    - Upper (`false`): `h base * V(primes) * (1 + (rosserExpectedGap g primes).1 cap)` (all `cap`);
    - Lower (`true`): `h base * V(primes) * (1 - (rosserExpectedGap g primes).2 cap)` (all `cap ≥ maxPrimeCost primes`)! -/
theorem rosserDivisorSum_mult_eq_expectedGap (g : ℕ → ℝ) (primes : List (ℕ × ℕ))
    (hsorted : SortedCosts primes)
    (hprimes : ∀ q ∈ primes, q.1.Prime) (hnodup : (primes.map Prod.fst).Nodup)
    (hg : ∀ q ∈ primes, 0 ≤ g q.1 ∧ g q.1 < 1) :
    ∀ (h : ℕ → ℝ) (base : ℕ),
      (∀ q ∈ primes, Nat.Coprime q.1 base) →
      (∀ q ∈ primes, ∀ d : ℕ, Nat.Coprime q.1 d → h (q.1 * d) = g q.1 * h d) →
      (∀ cap : ℕ,
        rosserDivisorSum (fun d => h (base * d)) false cap primes =
          h base * (primes.map (fun q => 1 - g q.1)).prod *
            (1 + (rosserExpectedGap g primes).1 cap)) ∧
      (∀ cap : ℕ, maxPrimeCost primes ≤ cap →
        rosserDivisorSum (fun d => h (base * d)) true cap primes =
          h base * (primes.map (fun q => 1 - g q.1)).prod *
            (1 - (rosserExpectedGap g primes).2 cap)) := by
  induction hsorted with
  | nil =>
    intro h base _ _
    simp [rosserDivisorSum, rosserExpectedGap]
  | @cons p cost rest hle hrest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    have hmax_rest : maxPrimeCost rest ≤ cost := maxPrimeCost_le_of_sorted hle
    have hp_prime : p.Prime := hprimes (p, cost) (by simp)
    have hgp : 0 ≤ g p ∧ g p < 1 := hg (p, cost) (by simp)
    have h1gp_ne : (1 - g p) ≠ 0 := by linarith [hgp.2]
    have hrest_primes : ∀ q ∈ rest, q.1.Prime := fun q hq => hprimes q (List.mem_cons_of_mem _ hq)
    have hrest_g : ∀ q ∈ rest, 0 ≤ g q.1 ∧ g q.1 < 1 := fun q hq => hg q (List.mem_cons_of_mem _ hq)
    have ih_rest := ih hrest_primes hnodup.2 hrest_g
    intro h base hcop hmult
    have hcop_p : Nat.Coprime p base := hcop (p, cost) (by simp)
    have hcop_rest : ∀ q ∈ rest, Nat.Coprime q.1 base := fun q hq => hcop q (List.mem_cons_of_mem _ hq)
    have hmult_rest : ∀ q ∈ rest, ∀ d : ℕ, Nat.Coprime q.1 d → h (q.1 * d) = g q.1 * h d :=
      fun q hq => hmult q (List.mem_cons_of_mem _ hq)
    have hbase_rest := ih_rest h base hcop_rest hmult_rest
    have hp_cop_prod : Nat.Coprime p (rest.map Prod.fst).prod :=
      coprime_prime_list_prod hp_prime
        (fun q hq => by
          rcases List.mem_map.mp hq with ⟨r, hr, rfl⟩
          exact hrest_primes r hr)
        hnodup.1
    have hscale : ∀ side' cap',
        rosserDivisorSum (fun d => h (base * (p * d))) side' cap' rest =
          g p * rosserDivisorSum (fun d => h (base * d)) side' cap' rest := by
      intro side' cap'
      rw [← rosserDivisorSum_const_mul]
      refine rosserDivisorSum_congr rest (fun d hd => ?_) side' cap'
      have hcop_pd : Nat.Coprime p d := Nat.Coprime.coprime_dvd_right hd hp_cop_prod
      have hcop_pbd : Nat.Coprime p (base * d) := hcop_p.mul_right hcop_pd
      rw [show base * (p * d) = p * (base * d) by ring]
      exact hmult (p, cost) (by simp) (base * d) hcop_pbd
    set V_rest := (rest.map (fun q => 1 - g q.1)).prod
    set tp := (rosserExpectedGap g rest).1
    set tm := (rosserExpectedGap g rest).2
    constructor
    · intro cap
      simp only [rosserDivisorSum, rosserExpectedGap, List.map_cons, List.prod_cons]
      rw [hbase_rest.1 cap]
      split_ifs with hacc
      · have hrem : maxPrimeCost rest ≤ cap - cost := by lia
        rw [hscale true (cap - cost), hbase_rest.2 (cap - cost) hrem]
        field_simp [h1gp_ne]
        ring
      · rw [sub_zero]
        field_simp [h1gp_ne]
        ring
    · intro cap hcap
      have hcost_le : cost ≤ cap := hcap
      simp only [rosserDivisorSum, rosserExpectedGap, hcost_le, ↓reduceIte,
        List.map_cons, List.prod_cons]
      rw [hbase_rest.2 cap (hmax_rest.trans hcost_le),
        hscale false (cap - cost), hbase_rest.1 (cap - cost)]
      field_simp [h1gp_ne]
      ring

/-- Inductive predicate for divisors `d` actually supported in `rosserDivisorSum f side cap primes`:
    `d` is a squarefree product of distinct primes from `primes` whose accumulated bin cost is `≤ cap`. -/
inductive RosserDivisor : Bool → ℕ → List (ℕ × ℕ) → ℕ → Prop where
  | nil (side : Bool) (cap : ℕ) : RosserDivisor side cap [] 1
  | skip {side : Bool} {cap p cost : ℕ} {rest : List (ℕ × ℕ)} {d : ℕ}
      (hd : RosserDivisor side cap rest d) :
      RosserDivisor side cap ((p, cost) :: rest) d
  | takeFalse {cap p cost : ℕ} {rest : List (ℕ × ℕ)} {d : ℕ}
      (hcond : cost ≤ cap ∧ 3 * cost < cap)
      (hd : RosserDivisor true (cap - cost) rest d) :
      RosserDivisor false cap ((p, cost) :: rest) (p * d)
  | takeTrue {cap p cost : ℕ} {rest : List (ℕ × ℕ)} {d : ℕ}
      (hcond : cost ≤ cap)
      (hd : RosserDivisor false (cap - cost) rest d) :
      RosserDivisor true cap ((p, cost) :: rest) (p * d)

theorem RosserDivisor.dvd_prod {side : Bool} {cap : ℕ} {primes : List (ℕ × ℕ)} {d : ℕ}
    (hd : RosserDivisor side cap primes d) : d ∣ (primes.map Prod.fst).prod := by
  induction hd with
  | nil => exact dvd_refl 1
  | skip _ ih => exact dvd_trans ih (dvd_mul_left _ _)
  | takeFalse _ _ ih => simpa [List.map_cons, List.prod_cons] using mul_dvd_mul_left _ ih
  | takeTrue _ _ ih => simpa [List.map_cons, List.prod_cons] using mul_dvd_mul_left _ ih

theorem RosserDivisor.odd {side : Bool} {cap : ℕ} {primes : List (ℕ × ℕ)} {d : ℕ}
    (hd : RosserDivisor side cap primes d) (hp : ∀ q ∈ primes, Odd q.1) : Odd d := by
  induction hd with
  | nil => exact odd_one
  | skip _ ih => exact ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))
  | @takeFalse _ p cost _ _ _ _ ih =>
    exact (hp (p, cost) (by simp)).mul (ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)))
  | @takeTrue _ p cost _ _ _ _ ih =>
    exact (hp (p, cost) (by simp)).mul (ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)))

theorem RosserDivisor.pos {side : Bool} {cap : ℕ} {primes : List (ℕ × ℕ)} {d : ℕ}
    (hd : RosserDivisor side cap primes d) (hp : ∀ q ∈ primes, 0 < q.1) : 0 < d := by
  induction hd with
  | nil => exact Nat.one_pos
  | skip _ ih => exact ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))
  | @takeFalse _ p cost _ _ _ _ ih =>
    exact Nat.mul_pos (hp (p, cost) (by simp)) (ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)))
  | @takeTrue _ p cost _ _ _ _ ih =>
    exact Nat.mul_pos (hp (p, cost) (by simp)) (ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)))

theorem RosserDivisor.coprime {side : Bool} {cap m : ℕ} {primes : List (ℕ × ℕ)} {d : ℕ}
    (hd : RosserDivisor side cap primes d) (hp : ∀ q ∈ primes, Nat.Coprime q.1 m) : Nat.Coprime d m := by
  induction hd with
  | nil => exact Nat.coprime_one_left m
  | skip _ ih => exact ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))
  | @takeFalse _ p cost _ _ _ _ ih =>
    exact (hp (p, cost) (by simp)).mul_left (ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)))
  | @takeTrue _ p cost _ _ _ _ ih =>
    exact (hp (p, cost) (by simp)).mul_left (ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)))

theorem RosserDivisor.le_exp {side : Bool} {cap stepInv : ℕ} {primes : List (ℕ × ℕ)} {d : ℕ}
    (hsi : 0 < stepInv)
    (hd : RosserDivisor side cap primes d)
    (hcost : ∀ q ∈ primes, (q.1 : ℝ) ≤ Real.exp ((q.2 : ℝ) / (stepInv : ℝ))) :
    (d : ℝ) ≤ Real.exp ((cap : ℝ) / (stepInv : ℝ)) := by
  have hsiR : (0 : ℝ) < (stepInv : ℝ) := Nat.cast_pos.mpr hsi
  induction hd with
  | nil =>
    simp only [Nat.cast_one]
    exact Real.one_le_exp (div_nonneg (Nat.cast_nonneg _) hsiR.le)
  | skip _ ih => exact ih (fun q hq => hcost q (List.mem_cons_of_mem _ hq))
  | @takeFalse cap p cost rest d hcond _ ih =>
    have hp := hcost (p, cost) (by simp)
    have hr := ih (fun q hq => hcost q (List.mem_cons_of_mem _ hq))
    have hsum : ((cost : ℝ) / (stepInv : ℝ)) + (((cap - cost : ℕ) : ℝ) / (stepInv : ℝ)) =
        (cap : ℝ) / (stepInv : ℝ) := by
      rw [Nat.cast_sub hcond.1]; ring
    calc
      ((p * d : ℕ) : ℝ) = (p : ℝ) * (d : ℝ) := by push_cast; ring
      _ ≤ Real.exp ((cost : ℝ) / (stepInv : ℝ)) * Real.exp (((cap - cost : ℕ) : ℝ) / (stepInv : ℝ)) :=
            mul_le_mul hp hr (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = Real.exp ((cap : ℝ) / (stepInv : ℝ)) := by rw [← Real.exp_add, hsum]
  | @takeTrue cap p cost rest d hcond _ ih =>
    have hp := hcost (p, cost) (by simp)
    have hr := ih (fun q hq => hcost q (List.mem_cons_of_mem _ hq))
    have hsum : ((cost : ℝ) / (stepInv : ℝ)) + (((cap - cost : ℕ) : ℝ) / (stepInv : ℝ)) =
        (cap : ℝ) / (stepInv : ℝ) := by
      rw [Nat.cast_sub hcond]; ring
    calc
      ((p * d : ℕ) : ℝ) = (p : ℝ) * (d : ℝ) := by push_cast; ring
      _ ≤ Real.exp ((cost : ℝ) / (stepInv : ℝ)) * Real.exp (((cap - cost : ℕ) : ℝ) / (stepInv : ℝ)) :=
            mul_le_mul hp hr (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = Real.exp ((cap : ℝ) / (stepInv : ℝ)) := by rw [← Real.exp_add, hsum]

/-- Triangle-inequality bound for `rosserDivisorSum` via `rosserSupportCount`,
    quantifying ONLY over divisors `d` actually in `RosserDivisor side cap primes`! -/
theorem abs_rosserDivisorSum_le_supportCount (f : ℕ → ℝ) (primes : List (ℕ × ℕ)) {B : ℝ} (_hB : 0 ≤ B) :
    ∀ (side : Bool) (cap : ℕ),
      (∀ d : ℕ, RosserDivisor side cap primes d → |f d| ≤ B) →
      |rosserDivisorSum f side cap primes| ≤ (rosserSupportCount side cap primes : ℝ) * B := by
  induction primes generalizing f with
  | nil =>
    intro side cap hf
    simp only [rosserDivisorSum, rosserSupportCount, Nat.cast_one, one_mul]
    exact hf 1 (RosserDivisor.nil side cap)
  | cons hd rest ih =>
    rcases hd with ⟨p, cost⟩
    intro side cap hf
    have hrest : ∀ d : ℕ, RosserDivisor side cap rest d → |f d| ≤ B := fun d hd =>
      hf d (RosserDivisor.skip hd)
    cases side <;> simp only [rosserDivisorSum, rosserSupportCount] <;> split_ifs with hcond
    · have hmul : ∀ d : ℕ, RosserDivisor true (cap - cost) rest d → |f (p * d)| ≤ B := fun d hd =>
        hf (p * d) (RosserDivisor.takeFalse hcond hd)
      calc
        |rosserDivisorSum f false cap rest -
            rosserDivisorSum (fun d => f (p * d)) true (cap - cost) rest|
            ≤ |rosserDivisorSum f false cap rest| +
              |rosserDivisorSum (fun d => f (p * d)) true (cap - cost) rest| := abs_sub _ _
        _ ≤ (rosserSupportCount false cap rest : ℝ) * B +
            (rosserSupportCount true (cap - cost) rest : ℝ) * B :=
              add_le_add (ih f false cap hrest) (ih (fun d => f (p * d)) true (cap - cost) hmul)
        _ = ((rosserSupportCount false cap rest + rosserSupportCount true (cap - cost) rest : ℕ) : ℝ) * B := by
              push_cast; ring
    · simp only [sub_zero, add_zero]
      exact ih f false cap hrest
    · have hmul : ∀ d : ℕ, RosserDivisor false (cap - cost) rest d → |f (p * d)| ≤ B := fun d hd =>
        hf (p * d) (RosserDivisor.takeTrue hcond hd)
      calc
        |rosserDivisorSum f true cap rest -
            rosserDivisorSum (fun d => f (p * d)) false (cap - cost) rest|
            ≤ |rosserDivisorSum f true cap rest| +
              |rosserDivisorSum (fun d => f (p * d)) false (cap - cost) rest| := abs_sub _ _
        _ ≤ (rosserSupportCount true cap rest : ℝ) * B +
            (rosserSupportCount false (cap - cost) rest : ℝ) * B :=
              add_le_add (ih f true cap hrest) (ih (fun d => f (p * d)) false (cap - cost) hmul)
        _ = ((rosserSupportCount true cap rest + rosserSupportCount false (cap - cost) rest : ℕ) : ℝ) * B := by
              push_cast; ring
    · simp only [sub_zero, add_zero]
      exact ih f true cap hrest

/-- Deleting primes `p ∣ N` (setting `g₁ p = 0`) leaves `rosserExpectedGap` identical to filtering them out. -/
theorem rosserExpectedGap_deletion_eq_filter (g : ℕ → ℝ) (P : ℕ → Bool) (primes : List (ℕ × ℕ)) :
    rosserExpectedGap (fun p => if P p then g p else 0) primes =
      rosserExpectedGap g (primes.filter (fun q => P q.1)) := by
  induction primes with
  | nil => simp [rosserExpectedGap]
  | cons hd rest ih =>
    rcases hd with ⟨p, cost⟩
    cases hPp : P p
    · simp only [List.filter_cons, hPp, Bool.false_eq_true, ↓reduceIte, rosserExpectedGap, ih]
      ext k <;> simp
    · simp only [List.filter_cons, hPp, ↓reduceIte, rosserExpectedGap, ih]

/-- Filtering out deleted primes can only decrease `rosserSupportCount`. -/
theorem rosserSupportCount_filter_le (P : ℕ × ℕ → Bool) (primes : List (ℕ × ℕ)) :
    ∀ (side : Bool) (cap : ℕ),
      rosserSupportCount side cap (primes.filter P) ≤ rosserSupportCount side cap primes := by
  induction primes with
  | nil => intro side cap; simp [rosserSupportCount]
  | cons hd rest ih =>
    rcases hd with ⟨p, cost⟩
    intro side cap
    cases hP : P (p, cost)
    · simp only [List.filter_cons, hP, Bool.false_eq_true, ↓reduceIte]
      cases side <;> simp only [rosserSupportCount] <;> exact (ih _ cap).trans (Nat.le_add_right _ _)
    · simp only [List.filter_cons, hP, ↓reduceIte]
      cases side <;> simp only [rosserSupportCount] <;> split_ifs
      · exact Nat.add_le_add (ih false cap) (ih true (cap - cost))
      · exact Nat.add_le_add (ih false cap) le_rfl
      · exact Nat.add_le_add (ih true cap) (ih false (cap - cost))
      · exact Nat.add_le_add (ih true cap) le_rfl

/-- Filtering a `SortedCosts` list preserves `SortedCosts` and does not increase `maxPrimeCost`. -/
theorem sortedCosts_filter {P : ℕ × ℕ → Bool} {primes : List (ℕ × ℕ)} (hs : SortedCosts primes) :
    SortedCosts (primes.filter P) ∧ maxPrimeCost (primes.filter P) ≤ maxPrimeCost primes := by
  induction hs with
  | nil => exact ⟨SortedCosts.nil, le_rfl⟩
  | @cons p cost rest hle _ ih =>
    have hmax_rest : maxPrimeCost rest ≤ cost := maxPrimeCost_le_of_sorted hle
    cases hP : P (p, cost)
    · simp only [List.filter_cons, hP, Bool.false_eq_true, ↓reduceIte]
      exact ⟨ih.1, ih.2.trans hmax_rest⟩
    · simp only [List.filter_cons, hP, ↓reduceIte]
      refine ⟨SortedCosts.cons (fun q hq => hle q (List.mem_of_mem_filter hq)) ih.1, le_rfl⟩

/-- Smoothed Von Mangoldt sum in the arithmetic progression `n ≡ N (mod d)` for `n < N`. -/
def progressionSum (mode : WeightMode) (N d : ℕ) : ℝ :=
  ∑ n ∈ (Finset.range N).filter (fun n => d ∣ N - n), vonMangoldtWeight mode N n

/-- Arithmetic-progression error `E_mode(N; d) = progressionSum mode N d - X(mode, N) / φ(d)`. -/
def progressionRem (mode : WeightMode) (N d : ℕ) : ℝ :=
  progressionSum mode N d - modeVolumeX mode (N : ℝ) / (Nat.totient d : ℝ)

/-- Coprime-restricted smoothed Von Mangoldt sum in `n ≡ N (mod d)`, `(n, K) = 1`, `n < N`. -/
def progressionSumCoprime (mode : WeightMode) (N K d : ℕ) : ℝ :=
  ∑ n ∈ (Finset.range N).filter (fun n => Nat.Coprime n K ∧ d ∣ N - n), vonMangoldtWeight mode N n

/-- Coprime-restricted arithmetic-progression error `E_mode(N; K, d)`. -/
def progressionRemCoprime (mode : WeightMode) (N K d : ℕ) : ℝ :=
  progressionSumCoprime mode N K d - modeVolumeX mode (N : ℝ) / (Nat.totient d : ℝ)

/-- Coprime modulus `K = ∏_{i < m, ps i ∤ N} ps i` for a pruned stopping tree. -/
def treeCoprimeMod (ps : ℕ → ℕ) (m N : ℕ) : ℕ :=
  ∏ i ∈ Finset.range m, if ¬ ps i ∣ N then ps i else 1

theorem treeCoprimeMod_ne_zero (ps : ℕ → ℕ) (m N : ℕ)
    (hp : ∀ i < m, (ps i).Prime ∧ 3 ≤ ps i) : treeCoprimeMod ps m N ≠ 0 := by
  unfold treeCoprimeMod
  rw [Finset.prod_ne_zero_iff]
  intro i hi
  by_cases hnd : ¬ ps i ∣ N
  · simp [hnd, (hp i (Finset.mem_range.mp hi)).1.ne_zero]
  · simp [hnd]

theorem treeCoprimeMod_primeFactors_card_le (ps : ℕ → ℕ) (m N : ℕ)
    (hp : ∀ i < m, (ps i).Prime ∧ 3 ≤ ps i) :
    (treeCoprimeMod ps m N).primeFactors.card ≤ m := by
  have hsub : (treeCoprimeMod ps m N).primeFactors ⊆ (Finset.range m).image ps := by
    intro q hq
    rw [Nat.mem_primeFactors] at hq
    rcases hq with ⟨hqP, hqDvd, _⟩
    unfold treeCoprimeMod at hqDvd
    have hex : ∃ i ∈ Finset.range m, q ∣ (if ¬ ps i ∣ N then ps i else 1) := by
      have hind : ∀ s : Finset ℕ, q ∣ ∏ i ∈ s, (if ¬ ps i ∣ N then ps i else 1) →
          ∃ i ∈ s, q ∣ (if ¬ ps i ∣ N then ps i else 1) := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro h; simp at h; exact absurd h hqP.ne_one
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha]
          intro h
          rcases hqP.dvd_mul.mp h with h1 | h2
          · exact ⟨a, Finset.mem_insert_self a s, h1⟩
          · rcases ih h2 with ⟨i, hi, hqi⟩
            exact ⟨i, Finset.mem_insert_of_mem hi, hqi⟩
      exact hind (Finset.range m) hqDvd
    rcases hex with ⟨i, hi, hqi⟩
    by_cases hnd : ¬ ps i ∣ N
    · simp only [hnd] at hqi
      have hpi := (hp i (Finset.mem_range.mp hi)).1
      have heq : q = ps i := (Nat.prime_dvd_prime_iff_eq hqP hpi).mp hqi
      exact Finset.mem_image.mpr ⟨i, hi, heq.symm⟩
    · simp only [hnd] at hqi
      exact absurd (Nat.dvd_one.mp hqi) hqP.ne_one
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

/-- Prime-power deletion bound: removing `{n < N : ¬ (n, K) = 1}` from any nonnegative
    sub-sum of `vonMangoldtWeight` costs at most `modeWeightMax * log N * ω(K)`. -/
theorem sum_vonMangoldtWeight_not_coprime_le (mode : WeightMode) {N K : ℕ}
    (hN : 1 ≤ N) (hK : K ≠ 0) :
    (∑ n ∈ (Finset.range N).filter (fun n => ¬ Nat.Coprime n K), vonMangoldtWeight mode N n) ≤
      modeWeightMax mode * Real.log (N : ℝ) * (K.primeFactors.card : ℝ) := by
  classical
  have hwm_nn : 0 ≤ modeWeightMax mode := (modeWeightMax_pos mode).le
  have hN_pos : 0 < N := by lia
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hpoint : ∀ n ∈ (Finset.range N).filter (fun n => ¬ Nat.Coprime n K),
      vonMangoldtWeight mode N n ≤
        ∑ p ∈ K.primeFactors,
          if ∃ a : ℕ, 1 ≤ a ∧ n = p ^ a then modeWeightMax mode * Real.log (p : ℝ) else 0 := by
    intro n hn
    have hn_lt : n < N := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
    have hnc : ¬ Nat.Coprime n K := (Finset.mem_filter.mp hn).2
    have hrhs_nn : ∀ p ∈ K.primeFactors,
        0 ≤ (if ∃ a : ℕ, 1 ≤ a ∧ n = p ^ a then modeWeightMax mode * Real.log (p : ℝ) else 0) := by
      intro p hp
      split_ifs
      · exact mul_nonneg hwm_nn (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le))
      · exact le_rfl
    by_cases hpp : IsPrimePow n
    · rw [isPrimePow_nat_iff] at hpp
      rcases hpp with ⟨p, a, hp, ha, hpa⟩
      have hpK : p ∣ K := by
        by_contra hnd
        have hcop : Nat.Coprime p K := hp.coprime_iff_not_dvd.mpr hnd
        exact hnc (hpa ▸ hcop.pow_left a)
      have hp_mem : p ∈ K.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpK, hK⟩
      have hΛ : ArithmeticFunction.vonMangoldt n = Real.log (p : ℝ) := by
        rw [← hpa, ArithmeticFunction.vonMangoldt_apply_pow ha.ne',
          ArithmeticFunction.vonMangoldt_apply_prime hp]
      have hw : modeWeight mode ((n : ℝ) / (N : ℝ)) ≤ modeWeightMax mode :=
        modeWeight_le_max mode (div_nonneg (Nat.cast_nonneg n) hNR_pos.le)
          ((div_le_one hNR_pos).mpr (by exact_mod_cast hn_lt.le))
      have hterm : vonMangoldtWeight mode N n ≤ modeWeightMax mode * Real.log (p : ℝ) := by
        unfold vonMangoldtWeight
        rw [hΛ]
        have hlp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
        calc Real.log (p : ℝ) * modeWeight mode ((n : ℝ) / (N : ℝ))
            ≤ Real.log (p : ℝ) * modeWeightMax mode := mul_le_mul_of_nonneg_left hw hlp_nn
          _ = modeWeightMax mode * Real.log (p : ℝ) := mul_comm _ _
      have hex : ∃ a : ℕ, 1 ≤ a ∧ n = p ^ a := ⟨a, ha, hpa.symm⟩
      calc vonMangoldtWeight mode N n
          ≤ if ∃ a : ℕ, 1 ≤ a ∧ n = p ^ a then modeWeightMax mode * Real.log (p : ℝ) else 0 := by
            simp [hex, hterm]
        _ ≤ ∑ q ∈ K.primeFactors,
              if ∃ a : ℕ, 1 ≤ a ∧ n = q ^ a then modeWeightMax mode * Real.log (q : ℝ) else 0 :=
            Finset.single_le_sum hrhs_nn hp_mem
    · have h0 : vonMangoldtWeight mode N n = 0 := by
        unfold vonMangoldtWeight
        rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp, zero_mul]
      rw [h0]
      exact Finset.sum_nonneg hrhs_nn
  have h1 := Finset.sum_le_sum hpoint
  rw [Finset.sum_comm] at h1
  have hper_p : ∀ p ∈ K.primeFactors,
      (∑ n ∈ (Finset.range N).filter (fun n => ¬ Nat.Coprime n K),
        if ∃ a : ℕ, 1 ≤ a ∧ n = p ^ a then modeWeightMax mode * Real.log (p : ℝ) else 0) ≤
      modeWeightMax mode * Real.log (N : ℝ) := by
    intro p hp
    have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hlp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpP.one_lt.le)
    rw [← Finset.sum_filter]
    set S := ((Finset.range N).filter (fun n => ¬ Nat.Coprime n K)).filter
      (fun n => ∃ a : ℕ, 1 ≤ a ∧ n = p ^ a)
    have hsub : S ⊆ (Finset.Icc 1 (Nat.log p N)).image (fun a => p ^ a) := by
      intro n hn
      simp only [S, Finset.mem_filter, Finset.mem_range] at hn
      rcases hn.2 with ⟨a, ha1, rfl⟩
      exact Finset.mem_image.mpr ⟨a, Finset.mem_Icc.mpr ⟨ha1, Nat.le_log_of_pow_le hpP.one_lt hn.1.1.le⟩, rfl⟩
    have hcard : S.card ≤ Nat.log p N := by
      calc S.card ≤ ((Finset.Icc 1 (Nat.log p N)).image (fun a => p ^ a)).card := Finset.card_le_card hsub
        _ ≤ (Finset.Icc 1 (Nat.log p N)).card := Finset.card_image_le
        _ = Nat.log p N := by simp
    have hlog_mul : (Nat.log p N : ℝ) * Real.log (p : ℝ) ≤ Real.log (N : ℝ) := by
      have hpow_le : (p ^ Nat.log p N : ℕ) ≤ N := Nat.pow_log_le_self p hN_pos.ne'
      have hpow_leR : ((p ^ Nat.log p N : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hpow_le
      have hpow_pos : (0 : ℝ) < ((p ^ Nat.log p N : ℕ) : ℝ) := by
        exact_mod_cast pow_pos hpP.pos (Nat.log p N)
      have hrl := Real.log_le_log hpow_pos hpow_leR
      rw [Nat.cast_pow, Real.log_pow] at hrl
      exact hrl
    rw [Finset.sum_const, nsmul_eq_mul]
    calc (S.card : ℝ) * (modeWeightMax mode * Real.log (p : ℝ))
        = modeWeightMax mode * ((S.card : ℝ) * Real.log (p : ℝ)) := by ring
      _ ≤ modeWeightMax mode * ((Nat.log p N : ℝ) * Real.log (p : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hlp_nn) hwm_nn
      _ ≤ modeWeightMax mode * Real.log (N : ℝ) :=
          mul_le_mul_of_nonneg_left hlog_mul hwm_nn
  calc
    (∑ n ∈ (Finset.range N).filter (fun n => ¬ Nat.Coprime n K), vonMangoldtWeight mode N n)
        ≤ ∑ p ∈ K.primeFactors,
            ∑ n ∈ (Finset.range N).filter (fun n => ¬ Nat.Coprime n K),
              if ∃ a : ℕ, 1 ≤ a ∧ n = p ^ a then modeWeightMax mode * Real.log (p : ℝ) else 0 := h1
    _ ≤ ∑ _p ∈ K.primeFactors, (modeWeightMax mode * Real.log (N : ℝ)) := Finset.sum_le_sum hper_p
    _ = modeWeightMax mode * Real.log (N : ℝ) * (K.primeFactors.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

private lemma del_term_div_XV_le (mode : WeightMode) {N : ℕ} {a b v VNz cK mCap cardR : ℝ}
    (hN : 0 < N) (hv : 0 < v) (hVN : 0 < VNz) (hv_le : v ≤ VNz)
    (hlo : a ≤ Real.log (N : ℝ)) (hhi : Real.log (N : ℝ) ≤ b)
    (hcK_nn : 0 ≤ cK) (hcK_le : cK ≤ mCap) (hcard_nn : 0 ≤ cardR) :
    (cardR * (modeWeightMax mode * Real.log (N : ℝ) * cK)) /
      (modeVolumeX mode (N : ℝ) * VNz) ≤
    ((modeWeightMax mode * modeNormConst mode * b / v) * Real.exp (-a)) * (mCap * cardR) := by
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hwm : 0 < modeWeightMax mode := modeWeightMax_pos mode
  have hnc : 0 < modeNormConst mode := modeNormConst_pos mode
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hb_nn : 0 ≤ b := hlog_nn.trans hhi
  have hmCap_nn : 0 ≤ mCap := hcK_nn.trans hcK_le
  have hN_inv : (1 : ℝ) / (N : ℝ) ≤ Real.exp (-a) := by
    rw [one_div, Real.exp_neg, inv_le_inv₀ hNR (Real.exp_pos _), ← Real.exp_log hNR]
    exact Real.exp_le_exp.mpr hlo
  have hV_inv : (1 : ℝ) / VNz ≤ 1 / v := one_div_le_one_div_of_le hv hv_le
  have h1 : modeWeightMax mode * Real.log (N : ℝ) * cK ≤ modeWeightMax mode * b * mCap :=
    mul_le_mul (mul_le_mul_of_nonneg_left hhi hwm.le) hcK_le hcK_nn (mul_nonneg hwm.le hb_nn)
  have hrew :
      (cardR * (modeWeightMax mode * Real.log (N : ℝ) * cK)) / (modeVolumeX mode (N : ℝ) * VNz) =
      ((modeWeightMax mode * Real.log (N : ℝ) * cK) * modeNormConst mode * (1 / VNz) * (1 / (N : ℝ))) * cardR := by
    unfold modeVolumeX; field_simp [hNR.ne', hnc.ne', hVN.ne']
  rw [hrew]
  have hstep1 :
      (modeWeightMax mode * Real.log (N : ℝ) * cK) * modeNormConst mode * (1 / VNz) ≤
      (modeWeightMax mode * b * mCap) * modeNormConst mode * (1 / v) :=
    mul_le_mul (mul_le_mul_of_nonneg_right h1 hnc.le) hV_inv
      (div_nonneg zero_le_one hVN.le)
      (mul_nonneg (mul_nonneg (mul_nonneg hwm.le hb_nn) hmCap_nn) hnc.le)
  have hstep2 :
      ((modeWeightMax mode * Real.log (N : ℝ) * cK) * modeNormConst mode * (1 / VNz)) * (1 / (N : ℝ)) ≤
      ((modeWeightMax mode * b * mCap) * modeNormConst mode * (1 / v)) * Real.exp (-a) :=
    mul_le_mul hstep1 hN_inv (div_nonneg zero_le_one hNR.le)
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hwm.le hb_nn) hmCap_nn) hnc.le)
        (div_nonneg zero_le_one hv.le))
  calc
    ((modeWeightMax mode * Real.log (N : ℝ) * cK) * modeNormConst mode * (1 / VNz) * (1 / (N : ℝ))) * cardR
        ≤ (((modeWeightMax mode * b * mCap) * modeNormConst mode * (1 / v)) * Real.exp (-a)) * cardR :=
          mul_le_mul_of_nonneg_right hstep2 hcard_nn
    _ = ((modeWeightMax mode * modeNormConst mode * b / v) * Real.exp (-a)) * (mCap * cardR) := by ring

/-- **Rosser Lower Sieve Identity (`rosser_lower_sieve_bound`)**:
    Invokes `RosserBinDP.rosser_sandwich` and `RosserBinDP.rosserExpectedGap_le_one_and_deletion_mono`
    directly to lower-bound `sievedVonMangoldt mode N Z` by
    `X(mode, N) * V_N(Z) * (1 - T⁻_all(cap)) - |rosserDivisorSum (progressionRem mode N) true cap primesN|`. -/
theorem rosser_lower_sieve_bound (mode : WeightMode) {N : ℕ} (heven : Even N) {Z : ℝ}
    {allPrimes : List (ℕ × ℕ)} (hsorted : SortedCosts allPrimes)
    (hprimes : ∀ q ∈ allPrimes, q.1.Prime ∧ 3 ≤ q.1)
    (hnodup : (allPrimes.map Prod.fst).Nodup)
    (hcover : ∀ r : ℕ, r.Prime → ¬ r ∣ N → ((r : ℝ) ≤ Z ↔ r ∈ allPrimes.map Prod.fst))
    {cap : ℕ} (hcap : maxPrimeCost allPrimes ≤ cap) :
    let gAll : ℕ → ℝ := fun p => 1 / ((p : ℝ) - 1)
    let primesN := allPrimes.filter (fun q => decide (¬ q.1 ∣ N))
    modeVolumeX mode (N : ℝ) * sieveVolume N Z * (1 - (rosserExpectedGap gAll allPrimes).2 cap) -
      |rosserDivisorSum (fun d => progressionRem mode N d) true cap primesN| ≤
      sievedVonMangoldt mode N Z := by
  intro gAll primesN
  have hVN_pos : 0 < sieveVolume N Z := sieveVolume_pos_of_even heven Z
  have hfilt := sortedCosts_filter (P := fun q => decide (¬ q.1 ∣ N)) hsorted
  have hprimesN_p : ∀ q ∈ primesN, q.1.Prime := fun q hq =>
    (hprimes q (List.mem_of_mem_filter hq)).1
  have hprimesN_3 : ∀ q ∈ primesN, 3 ≤ q.1 := fun q hq =>
    (hprimes q (List.mem_of_mem_filter hq)).2
  have hnodupN : (primesN.map Prod.fst).Nodup := by
    have hsub : primesN.Sublist allPrimes := List.filter_sublist
    exact hnodup.sublist (hsub.map Prod.fst)
  -- Step 1: Pointwise Rosser lower sandwich (`RosserBinDP.rosser_sandwich`) on every `n < N`
  have hpoint :
      ∑ n ∈ Finset.range N,
        vonMangoldtWeight mode N n *
          (rosserWeight true cap primesN ((primesN.map Prod.fst).toFinset.filter (fun p => p ∣ N - n)) : ℝ) ≤
      sievedVonMangoldt mode N Z := by
    unfold sievedVonMangoldt
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun n hn => ?_
    have hnN : n ≤ N := (Finset.mem_range.mp hn).le
    have hw_nn : 0 ≤ vonMangoldtWeight mode N n := vonMangoldtWeight_nonneg mode hnN
    set Sn := (primesN.map Prod.fst).toFinset.filter (fun p => p ∣ N - n)
    have hsand := (rosser_sandwich primesN hfilt.1 Sn).2 cap (hfilt.2.trans hcap)
    have hind_eq : (unsievedIndicator primesN Sn : ℝ) =
        if ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n then 1 else 0 := by
      unfold unsievedIndicator
      rw [Int.cast_ite, Int.cast_one, Int.cast_zero]
      congr 1
      apply propext
      constructor
      · intro h r hr hrN hrZ hrdvd
        have hrmem : r ∈ allPrimes.map Prod.fst := (hcover r hr hrN).mp hrZ
        rcases List.mem_map.mp hrmem with ⟨q, hq, rfl⟩
        have hqN : q ∈ primesN := List.mem_filter.mpr ⟨hq, decide_eq_true hrN⟩
        apply h q hqN
        simp only [Sn, Finset.mem_filter, List.mem_toFinset]
        exact ⟨List.mem_map.mpr ⟨q, hqN, rfl⟩, hrdvd⟩
      · intro h q hq hqSn
        simp only [Sn, Finset.mem_filter, List.mem_toFinset] at hqSn
        have hq_all := List.mem_filter.mp hq
        have hq_ndvd : ¬ q.1 ∣ N := of_decide_eq_true hq_all.2
        have hq_prime : q.1.Prime := (hprimes q hq_all.1).1
        have hq_leZ : (q.1 : ℝ) ≤ Z := (hcover q.1 hq_prime hq_ndvd).mpr (List.mem_map.mpr ⟨q, hq_all.1, rfl⟩)
        exact h q.1 hq_prime hq_ndvd hq_leZ hqSn.2
    have hsandR : (rosserWeight true cap primesN Sn : ℝ) ≤
        if ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n then 1 else 0 := by
      rw [← hind_eq]; exact_mod_cast hsand
    calc
      vonMangoldtWeight mode N n * (rosserWeight true cap primesN Sn : ℝ)
          ≤ vonMangoldtWeight mode N n *
              (if ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n then 1 else 0) :=
            mul_le_mul_of_nonneg_left hsandR hw_nn
      _ = if ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n then vonMangoldtWeight mode N n else 0 := by
            split_ifs <;> ring
  -- Step 2: Expand LHS via `rosserDivisorSum` into main term + `progressionRem`
  have hexpand :
      (∑ n ∈ Finset.range N,
        vonMangoldtWeight mode N n *
          (rosserWeight true cap primesN ((primesN.map Prod.fst).toFinset.filter (fun p => p ∣ N - n)) : ℝ)) =
      rosserDivisorSum (fun d => progressionSum mode N d) true cap primesN := by
    have h1 : ∀ n ∈ Finset.range N,
        vonMangoldtWeight mode N n *
          (rosserWeight true cap primesN ((primesN.map Prod.fst).toFinset.filter (fun p => p ∣ N - n)) : ℝ) =
        rosserDivisorSum (fun d => if d ∣ N - n then vonMangoldtWeight mode N n else 0) true cap primesN := by
      intro n _
      set Sn := (primesN.map Prod.fst).toFinset.filter (fun p => p ∣ N - n)
      have heval := rosserDivisorSum_eval_eq_rosserWeight primesN hprimesN_p hnodupN (N - n) Sn
        (fun q hq => by
          simp only [Sn, Finset.mem_filter, List.mem_toFinset]
          exact ⟨fun h => h.2, fun hd => ⟨List.mem_map.mpr ⟨q, hq, rfl⟩, hd⟩⟩)
        true cap 1 (one_dvd _) (fun q _ => Nat.coprime_one_right q.1)
      simp only [one_mul] at heval
      rw [← heval, ← rosserDivisorSum_const_mul]
      refine rosserDivisorSum_congr primesN (fun d _ => ?_) true cap
      split_ifs <;> ring
    rw [Finset.sum_congr rfl h1, ← rosserDivisorSum_finset_sum]
    refine rosserDivisorSum_congr primesN (fun d _ => ?_) true cap
    unfold progressionSum
    rw [Finset.sum_filter]
  have hsplit_rem :
      rosserDivisorSum (fun d => progressionSum mode N d) true cap primesN =
        modeVolumeX mode (N : ℝ) * rosserDivisorSum (fun d => 1 / (Nat.totient d : ℝ)) true cap primesN +
        rosserDivisorSum (fun d => progressionRem mode N d) true cap primesN := by
    have hfun : (fun d => progressionSum mode N d) =
        fun d => modeVolumeX mode (N : ℝ) * (1 / (Nat.totient d : ℝ)) + progressionRem mode N d := by
      ext d; unfold progressionRem; ring
    rw [hfun, rosserDivisorSum_add, rosserDivisorSum_const_mul]
  -- Step 3: Evaluate main term via `rosserDivisorSum_mult_eq_expectedGap`
  have hgN : ∀ q ∈ primesN, 0 ≤ gAll q.1 ∧ gAll q.1 < 1 := fun q hq => by
    have h3 : (3 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast hprimesN_3 q hq
    refine ⟨div_nonneg zero_le_one (by linarith), ?_⟩
    dsimp [gAll]
    rw [div_lt_one (by linarith)]
    linarith
  have hmult_tot : ∀ q ∈ primesN, ∀ d : ℕ, Nat.Coprime q.1 d →
      (1 : ℝ) / (Nat.totient (q.1 * d) : ℝ) = gAll q.1 * ((1 : ℝ) / (Nat.totient d : ℝ)) := by
    intro q hq d hcop
    rw [Nat.totient_mul hcop, Nat.totient_prime (hprimesN_p q hq)]
    have h1 : 1 ≤ q.1 := (hprimesN_p q hq).one_le
    rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_one, one_div_mul_one_div]
  have hmain := (rosserDivisorSum_mult_eq_expectedGap gAll primesN hfilt.1 hprimesN_p hnodupN hgN
    (fun d => 1 / (Nat.totient d : ℝ)) 1 (fun q _ => Nat.coprime_one_right q.1) hmult_tot).2
    cap (hfilt.2.trans hcap)
  simp only [one_mul, Nat.totient_one, Nat.cast_one, div_one, one_mul] at hmain
  -- Step 4: Match `(primesN.map (fun q => 1 - gAll q.1)).prod = sieveVolume N Z`
  have hprod_eq : (primesN.map (fun q => 1 - gAll q.1)).prod = sieveVolume N Z := by
    unfold sieveVolume
    have hmap : (primesN.map (fun q => 1 - gAll q.1)).prod =
        ((primesN.map Prod.fst).map (fun p => 1 - gAll p)).prod := by
      rw [List.map_map]; rfl
    rw [hmap, ← List.prod_toFinset _ hnodupN]
    congr 1
    ext p
    simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro hp
      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
      have hqf := List.mem_filter.mp hq
      have hqp : q.1.Prime := (hprimes q hqf.1).1
      have hqnd : ¬ q.1 ∣ N := of_decide_eq_true hqf.2
      have hqZ : (q.1 : ℝ) ≤ Z := (hcover q.1 hqp hqnd).mpr (List.mem_map.mpr ⟨q, hqf.1, rfl⟩)
      have hZ_nn : 0 ≤ Z := le_trans (Nat.cast_nonneg q.1) hqZ
      have hfl : q.1 ≤ Nat.floor Z := (Nat.le_floor_iff hZ_nn).mpr hqZ
      exact ⟨by lia, hqp, hqnd⟩
    · rintro ⟨hpfl, hpp, hpnd⟩
      have hpZ : (p : ℝ) ≤ Z := by
        have hle : p ≤ Nat.floor Z := by lia
        have hZ_nn : 0 ≤ Z := by
          by_contra hneg
          have hfl0 : Nat.floor Z = 0 := Nat.floor_of_nonpos (le_of_not_ge hneg)
          have := hpp.pos; lia
        exact (Nat.le_floor_iff hZ_nn).mp hle
      have hmem := (hcover p hpp hpnd).mp hpZ
      rcases List.mem_map.mp hmem with ⟨q, hq, rfl⟩
      exact List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hq, decide_eq_true hpnd⟩, rfl⟩
  -- Step 5: Apply `RosserBinDP.rosserExpectedGap_le_one_and_deletion_mono`!
  have hmono := (rosserExpectedGap_le_one_and_deletion_mono
    (g₁ := fun p => if decide (¬ p ∣ N) then gAll p else 0) (g₂ := gAll) allPrimes hsorted
    (fun q hq => by
      have h3 : (3 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast (hprimes q hq).2
      refine ⟨by by_cases h : ¬ q.1 ∣ N <;> simp [h], div_nonneg zero_le_one (by linarith), ?_⟩
      dsimp [gAll]; rw [div_lt_one (by linarith)]; linarith)).2 cap hcap
  rw [rosserExpectedGap_deletion_eq_filter] at hmono
  have hXV_nn : 0 ≤ modeVolumeX mode (N : ℝ) * sieveVolume N Z :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg N) (modeNormConst_pos mode).le) hVN_pos.le
  have hmain_ge :
      modeVolumeX mode (N : ℝ) * sieveVolume N Z * (1 - (rosserExpectedGap gAll allPrimes).2 cap) ≤
        modeVolumeX mode (N : ℝ) * rosserDivisorSum (fun d => 1 / (Nat.totient d : ℝ)) true cap primesN := by
    rw [hmain, hprod_eq]
    have hmul := mul_le_mul_of_nonneg_left (by linarith : 1 - (rosserExpectedGap gAll allPrimes).2 cap ≤
      1 - (rosserExpectedGap gAll primesN).2 cap) hXV_nn
    linarith
  have hrem_abs : -|rosserDivisorSum (fun d => progressionRem mode N d) true cap primesN| ≤
      rosserDivisorSum (fun d => progressionRem mode N d) true cap primesN := neg_abs_le _
  rw [hexpand, hsplit_rem] at hpoint
  linarith

/-- **Coprime-Restricted Rosser Lower Sieve Identity (`rosser_lower_sieve_bound_coprime`)**:
    dropping `{n < N : ¬ (n, K) = 1}` only lowers `sievedVonMangoldt` (zero deletion fee!),
    producing `progressionRemCoprime mode N K d` directly for folded-head regrouping. -/
theorem rosser_lower_sieve_bound_coprime (mode : WeightMode) {N : ℕ} (heven : Even N) {Z : ℝ}
    {allPrimes : List (ℕ × ℕ)} (hsorted : SortedCosts allPrimes)
    (hprimes : ∀ q ∈ allPrimes, q.1.Prime ∧ 3 ≤ q.1)
    (hnodup : (allPrimes.map Prod.fst).Nodup)
    (hcover : ∀ r : ℕ, r.Prime → ¬ r ∣ N → ((r : ℝ) ≤ Z ↔ r ∈ allPrimes.map Prod.fst))
    {cap : ℕ} (hcap : maxPrimeCost allPrimes ≤ cap) (K : ℕ) :
    let gAll : ℕ → ℝ := fun p => 1 / ((p : ℝ) - 1)
    let primesN := allPrimes.filter (fun q => decide (¬ q.1 ∣ N))
    modeVolumeX mode (N : ℝ) * sieveVolume N Z * (1 - (rosserExpectedGap gAll allPrimes).2 cap) -
      |rosserDivisorSum (fun d => progressionRemCoprime mode N K d) true cap primesN| ≤
      sievedVonMangoldt mode N Z := by
  intro gAll primesN
  have hVN_pos : 0 < sieveVolume N Z := sieveVolume_pos_of_even heven Z
  have hfilt := sortedCosts_filter (P := fun q => decide (¬ q.1 ∣ N)) hsorted
  have hprimesN_p : ∀ q ∈ primesN, q.1.Prime := fun q hq =>
    (hprimes q (List.mem_of_mem_filter hq)).1
  have hprimesN_3 : ∀ q ∈ primesN, 3 ≤ q.1 := fun q hq =>
    (hprimes q (List.mem_of_mem_filter hq)).2
  have hnodupN : (primesN.map Prod.fst).Nodup :=
    hnodup.sublist (List.filter_sublist.map Prod.fst)
  have hpoint :
      ∑ n ∈ (Finset.range N).filter (fun n => Nat.Coprime n K),
        vonMangoldtWeight mode N n *
          (rosserWeight true cap primesN ((primesN.map Prod.fst).toFinset.filter (fun p => p ∣ N - n)) : ℝ) ≤
      sievedVonMangoldt mode N Z := by
    have hsub_le :
        ∑ n ∈ ((Finset.range N).filter (fun n => Nat.Coprime n K)).filter
          (fun n => ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n),
          vonMangoldtWeight mode N n ≤ sievedVonMangoldt mode N Z := by
      unfold sievedVonMangoldt
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro n hn; simp only [Finset.mem_filter] at hn ⊢; exact ⟨hn.1.1, hn.2⟩
      · intro n hn _; exact vonMangoldtWeight_nonneg mode (Finset.mem_range.mp (Finset.mem_filter.mp hn).1).le
    refine le_trans ?_ hsub_le
    rw [Finset.sum_filter (s := (Finset.range N).filter (fun n => Nat.Coprime n K))]
    refine Finset.sum_le_sum fun n hn => ?_
    have hnN : n ≤ N := (Finset.mem_range.mp (Finset.mem_filter.mp hn).1).le
    have hw_nn : 0 ≤ vonMangoldtWeight mode N n := vonMangoldtWeight_nonneg mode hnN
    set Sn := (primesN.map Prod.fst).toFinset.filter (fun p => p ∣ N - n)
    have hsand := (rosser_sandwich primesN hfilt.1 Sn).2 cap (hfilt.2.trans hcap)
    have hind_eq : (unsievedIndicator primesN Sn : ℝ) =
        if ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n then 1 else 0 := by
      unfold unsievedIndicator
      rw [Int.cast_ite, Int.cast_one, Int.cast_zero]
      congr 1; apply propext; constructor
      · intro h r hr hrN hrZ hrdvd
        rcases List.mem_map.mp ((hcover r hr hrN).mp hrZ) with ⟨q, hq, rfl⟩
        have hqN : q ∈ primesN := List.mem_filter.mpr ⟨hq, decide_eq_true hrN⟩
        exact h q hqN (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨q, hqN, rfl⟩), hrdvd⟩)
      · intro h q hq hqSn
        have hq_all := List.mem_filter.mp hq
        have hq_ndvd : ¬ q.1 ∣ N := of_decide_eq_true hq_all.2
        have hq_prime : q.1.Prime := (hprimes q hq_all.1).1
        have hq_leZ : (q.1 : ℝ) ≤ Z := (hcover q.1 hq_prime hq_ndvd).mpr (List.mem_map.mpr ⟨q, hq_all.1, rfl⟩)
        exact h q.1 hq_prime hq_ndvd hq_leZ (Finset.mem_filter.mp hqSn).2
    have hsandR : (rosserWeight true cap primesN Sn : ℝ) ≤
        if ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n then 1 else 0 := by
      rw [← hind_eq]; exact_mod_cast hsand
    calc vonMangoldtWeight mode N n * (rosserWeight true cap primesN Sn : ℝ)
        ≤ vonMangoldtWeight mode N n *
            (if ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n then 1 else 0) :=
          mul_le_mul_of_nonneg_left hsandR hw_nn
      _ = if ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n then vonMangoldtWeight mode N n else 0 := by
          split_ifs <;> ring
  have hexpand :
      (∑ n ∈ (Finset.range N).filter (fun n => Nat.Coprime n K),
        vonMangoldtWeight mode N n *
          (rosserWeight true cap primesN ((primesN.map Prod.fst).toFinset.filter (fun p => p ∣ N - n)) : ℝ)) =
      rosserDivisorSum (fun d => progressionSumCoprime mode N K d) true cap primesN := by
    have h1 : ∀ n ∈ (Finset.range N).filter (fun n => Nat.Coprime n K),
        vonMangoldtWeight mode N n *
          (rosserWeight true cap primesN ((primesN.map Prod.fst).toFinset.filter (fun p => p ∣ N - n)) : ℝ) =
        rosserDivisorSum (fun d => if d ∣ N - n then vonMangoldtWeight mode N n else 0) true cap primesN := by
      intro n _
      set Sn := (primesN.map Prod.fst).toFinset.filter (fun p => p ∣ N - n)
      have heval := rosserDivisorSum_eval_eq_rosserWeight primesN hprimesN_p hnodupN (N - n) Sn
        (fun q hq => by
          simp only [Sn, Finset.mem_filter, List.mem_toFinset]
          exact ⟨fun h => h.2, fun hd => ⟨List.mem_map.mpr ⟨q, hq, rfl⟩, hd⟩⟩)
        true cap 1 (one_dvd _) (fun q _ => Nat.coprime_one_right q.1)
      simp only [one_mul] at heval
      rw [← heval, ← rosserDivisorSum_const_mul]
      refine rosserDivisorSum_congr primesN (fun d _ => ?_) true cap
      split_ifs <;> ring
    rw [Finset.sum_congr rfl h1, ← rosserDivisorSum_finset_sum]
    refine rosserDivisorSum_congr primesN (fun d _ => ?_) true cap
    unfold progressionSumCoprime
    rw [← Finset.sum_filter]
    congr 1; ext n; simp only [Finset.mem_filter]; tauto
  have hsplit_rem :
      rosserDivisorSum (fun d => progressionSumCoprime mode N K d) true cap primesN =
        modeVolumeX mode (N : ℝ) * rosserDivisorSum (fun d => 1 / (Nat.totient d : ℝ)) true cap primesN +
        rosserDivisorSum (fun d => progressionRemCoprime mode N K d) true cap primesN := by
    have hfun : (fun d => progressionSumCoprime mode N K d) =
        fun d => modeVolumeX mode (N : ℝ) * (1 / (Nat.totient d : ℝ)) + progressionRemCoprime mode N K d := by
      ext d; unfold progressionRemCoprime; ring
    rw [hfun, rosserDivisorSum_add, rosserDivisorSum_const_mul]
  -- Step 3: Evaluate main term via `rosserDivisorSum_mult_eq_expectedGap`
  have hgN : ∀ q ∈ primesN, 0 ≤ gAll q.1 ∧ gAll q.1 < 1 := fun q hq => by
    have h3 : (3 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast hprimesN_3 q hq
    refine ⟨div_nonneg zero_le_one (by linarith), ?_⟩
    dsimp [gAll]
    rw [div_lt_one (by linarith)]
    linarith
  have hmult_tot : ∀ q ∈ primesN, ∀ d : ℕ, Nat.Coprime q.1 d →
      (1 : ℝ) / (Nat.totient (q.1 * d) : ℝ) = gAll q.1 * ((1 : ℝ) / (Nat.totient d : ℝ)) := by
    intro q hq d hcop
    rw [Nat.totient_mul hcop, Nat.totient_prime (hprimesN_p q hq)]
    have h1 : 1 ≤ q.1 := (hprimesN_p q hq).one_le
    rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_one, one_div_mul_one_div]
  have hmain := (rosserDivisorSum_mult_eq_expectedGap gAll primesN hfilt.1 hprimesN_p hnodupN hgN
    (fun d => 1 / (Nat.totient d : ℝ)) 1 (fun q _ => Nat.coprime_one_right q.1) hmult_tot).2
    cap (hfilt.2.trans hcap)
  simp only [one_mul, Nat.totient_one, Nat.cast_one, div_one, one_mul] at hmain
  -- Step 4: Match `(primesN.map (fun q => 1 - gAll q.1)).prod = sieveVolume N Z`
  have hprod_eq : (primesN.map (fun q => 1 - gAll q.1)).prod = sieveVolume N Z := by
    unfold sieveVolume
    have hmap : (primesN.map (fun q => 1 - gAll q.1)).prod =
        ((primesN.map Prod.fst).map (fun p => 1 - gAll p)).prod := by
      rw [List.map_map]; rfl
    rw [hmap, ← List.prod_toFinset _ hnodupN]
    congr 1
    ext p
    simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro hp
      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
      have hqf := List.mem_filter.mp hq
      have hqp : q.1.Prime := (hprimes q hqf.1).1
      have hqnd : ¬ q.1 ∣ N := of_decide_eq_true hqf.2
      have hqZ : (q.1 : ℝ) ≤ Z := (hcover q.1 hqp hqnd).mpr (List.mem_map.mpr ⟨q, hqf.1, rfl⟩)
      have hZ_nn : 0 ≤ Z := le_trans (Nat.cast_nonneg q.1) hqZ
      have hfl : q.1 ≤ Nat.floor Z := (Nat.le_floor_iff hZ_nn).mpr hqZ
      exact ⟨by lia, hqp, hqnd⟩
    · rintro ⟨hpfl, hpp, hpnd⟩
      have hpZ : (p : ℝ) ≤ Z := by
        have hle : p ≤ Nat.floor Z := by lia
        have hZ_nn : 0 ≤ Z := by
          by_contra hneg
          have hfl0 : Nat.floor Z = 0 := Nat.floor_of_nonpos (le_of_not_ge hneg)
          have := hpp.pos; lia
        exact (Nat.le_floor_iff hZ_nn).mp hle
      have hmem := (hcover p hpp hpnd).mp hpZ
      rcases List.mem_map.mp hmem with ⟨q, hq, rfl⟩
      exact List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hq, decide_eq_true hpnd⟩, rfl⟩
  -- Step 5: Apply `RosserBinDP.rosserExpectedGap_le_one_and_deletion_mono`!
  have hmono := (rosserExpectedGap_le_one_and_deletion_mono
    (g₁ := fun p => if decide (¬ p ∣ N) then gAll p else 0) (g₂ := gAll) allPrimes hsorted
    (fun q hq => by
      have h3 : (3 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast (hprimes q hq).2
      refine ⟨by by_cases h : ¬ q.1 ∣ N <;> simp [h], div_nonneg zero_le_one (by linarith), ?_⟩
      dsimp [gAll]; rw [div_lt_one (by linarith)]; linarith)).2 cap hcap
  rw [rosserExpectedGap_deletion_eq_filter] at hmono
  have hXV_nn : 0 ≤ modeVolumeX mode (N : ℝ) * sieveVolume N Z :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg N) (modeNormConst_pos mode).le) hVN_pos.le
  have hmain_ge :
      modeVolumeX mode (N : ℝ) * sieveVolume N Z * (1 - (rosserExpectedGap gAll allPrimes).2 cap) ≤
        modeVolumeX mode (N : ℝ) * rosserDivisorSum (fun d => 1 / (Nat.totient d : ℝ)) true cap primesN := by
    rw [hmain, hprod_eq]
    have hmul := mul_le_mul_of_nonneg_left (by linarith : 1 - (rosserExpectedGap gAll allPrimes).2 cap ≤
      1 - (rosserExpectedGap gAll primesN).2 cap) hXV_nn
    linarith
  have hrem_abs : -|rosserDivisorSum (fun d => progressionRemCoprime mode N K d) true cap primesN| ≤
      rosserDivisorSum (fun d => progressionRemCoprime mode N K d) true cap primesN := neg_abs_le _
  rw [hexpand, hsplit_rem] at hpoint
  linarith


/-- **Rosser Upper Sieve Identity (`rosser_upper_sieve_bound`)**:
    Invokes `RosserBinDP.rosser_sandwich` and `RosserBinDP.rosserExpectedGap_le_one_and_deletion_mono`
    directly to upper-bound `sievedVonMangoldtDvd mode N Z q₀` (for any `q₀` coprime to `allPrimes`) by
    `(X(mode, N) / φ(q₀)) * V_N(Z) * (1 + T⁺_all(cap)) + |rosserDivisorSum (d ↦ progressionRem(q₀ * d)) false cap primesN|`. -/
theorem rosser_upper_sieve_bound (mode : WeightMode) {N : ℕ} (heven : Even N) {Z : ℝ}
    {allPrimes : List (ℕ × ℕ)} (hsorted : SortedCosts allPrimes)
    (hprimes : ∀ q ∈ allPrimes, q.1.Prime ∧ 3 ≤ q.1)
    (hnodup : (allPrimes.map Prod.fst).Nodup)
    (hcover : ∀ r : ℕ, r.Prime → ¬ r ∣ N → ((r : ℝ) ≤ Z ↔ r ∈ allPrimes.map Prod.fst))
    {q₀ : ℕ} (hq₀_cop : ∀ q ∈ allPrimes, Nat.Coprime q.1 q₀)
    (cap : ℕ) :
    let gAll : ℕ → ℝ := fun p => 1 / ((p : ℝ) - 1)
    let primesN := allPrimes.filter (fun q => decide (¬ q.1 ∣ N))
    sievedVonMangoldtDvd mode N Z q₀ ≤
      (modeVolumeX mode (N : ℝ) / (Nat.totient q₀ : ℝ)) * sieveVolume N Z *
        (1 + (rosserExpectedGap gAll allPrimes).1 cap) +
      |rosserDivisorSum (fun d => progressionRem mode N (q₀ * d)) false cap primesN| := by
  intro gAll primesN
  have hVN_pos : 0 < sieveVolume N Z := sieveVolume_pos_of_even heven Z
  have hfilt := sortedCosts_filter (P := fun q => decide (¬ q.1 ∣ N)) hsorted
  have hprimesN_p : ∀ q ∈ primesN, q.1.Prime := fun q hq =>
    (hprimes q (List.mem_of_mem_filter hq)).1
  have hprimesN_3 : ∀ q ∈ primesN, 3 ≤ q.1 := fun q hq =>
    (hprimes q (List.mem_of_mem_filter hq)).2
  have hnodupN : (primesN.map Prod.fst).Nodup :=
    hnodup.sublist (List.filter_sublist.map Prod.fst)
  have hq₀_copN : ∀ q ∈ primesN, Nat.Coprime q.1 q₀ := fun q hq =>
    hq₀_cop q (List.mem_of_mem_filter hq)
  -- Step 1: Pointwise Rosser upper sandwich (`RosserBinDP.rosser_sandwich`) on `q₀ ∣ N - n`
  have hpoint :
      sievedVonMangoldtDvd mode N Z q₀ ≤
        ∑ n ∈ (Finset.range N).filter (fun n => q₀ ∣ N - n),
          vonMangoldtWeight mode N n *
            (rosserWeight false cap primesN ((primesN.map Prod.fst).toFinset.filter (fun p => p ∣ N - n)) : ℝ) := by
    unfold sievedVonMangoldtDvd
    have hsplit_f :
        (Finset.range N).filter (fun n => q₀ ∣ N - n ∧ ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n) =
        ((Finset.range N).filter (fun n => q₀ ∣ N - n)).filter
          (fun n => ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n) := by
      ext n; simp only [Finset.mem_filter]; tauto
    rw [hsplit_f, Finset.sum_filter]
    refine Finset.sum_le_sum fun n hn => ?_
    have hnN : n ≤ N := (Finset.mem_range.mp (Finset.mem_filter.mp hn).1).le
    have hw_nn : 0 ≤ vonMangoldtWeight mode N n := vonMangoldtWeight_nonneg mode hnN
    set Sn := (primesN.map Prod.fst).toFinset.filter (fun p => p ∣ N - n)
    have hsand := (rosser_sandwich primesN hfilt.1 Sn).1 cap
    have hind_eq : (unsievedIndicator primesN Sn : ℝ) =
        if ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n then 1 else 0 := by
      unfold unsievedIndicator
      rw [Int.cast_ite, Int.cast_one, Int.cast_zero]
      congr 1; apply propext; constructor
      · intro h r hr hrN hrZ hrdvd
        rcases List.mem_map.mp ((hcover r hr hrN).mp hrZ) with ⟨q, hq, rfl⟩
        have hqN : q ∈ primesN := List.mem_filter.mpr ⟨hq, decide_eq_true hrN⟩
        exact h q hqN (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨q, hqN, rfl⟩), hrdvd⟩)
      · intro h q hq hqSn
        have hq_all := List.mem_filter.mp hq
        have hq_ndvd : ¬ q.1 ∣ N := of_decide_eq_true hq_all.2
        have hq_prime : q.1.Prime := (hprimes q hq_all.1).1
        have hq_leZ : (q.1 : ℝ) ≤ Z := (hcover q.1 hq_prime hq_ndvd).mpr (List.mem_map.mpr ⟨q, hq_all.1, rfl⟩)
        exact h q.1 hq_prime hq_ndvd hq_leZ (Finset.mem_filter.mp hqSn).2
    have hsandR : (if ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n then (1 : ℝ) else 0) ≤
        (rosserWeight false cap primesN Sn : ℝ) := by
      rw [← hind_eq]; exact_mod_cast hsand
    calc
      (if ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n then vonMangoldtWeight mode N n else 0)
          = vonMangoldtWeight mode N n *
              (if ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n then (1 : ℝ) else 0) := by
            split_ifs <;> ring
      _ ≤ vonMangoldtWeight mode N n * (rosserWeight false cap primesN Sn : ℝ) :=
            mul_le_mul_of_nonneg_left hsandR hw_nn
  -- Step 2: Expand RHS via `rosserDivisorSum`
  have hexpand :
      (∑ n ∈ (Finset.range N).filter (fun n => q₀ ∣ N - n),
        vonMangoldtWeight mode N n *
          (rosserWeight false cap primesN ((primesN.map Prod.fst).toFinset.filter (fun p => p ∣ N - n)) : ℝ)) =
      rosserDivisorSum (fun d => progressionSum mode N (q₀ * d)) false cap primesN := by
    have h1 : ∀ n ∈ (Finset.range N).filter (fun n => q₀ ∣ N - n),
        vonMangoldtWeight mode N n *
          (rosserWeight false cap primesN ((primesN.map Prod.fst).toFinset.filter (fun p => p ∣ N - n)) : ℝ) =
        rosserDivisorSum (fun d => if q₀ * d ∣ N - n then vonMangoldtWeight mode N n else 0) false cap primesN := by
      intro n hn
      have hq₀_dvd : q₀ ∣ N - n := (Finset.mem_filter.mp hn).2
      set Sn := (primesN.map Prod.fst).toFinset.filter (fun p => p ∣ N - n)
      have heval := rosserDivisorSum_eval_eq_rosserWeight primesN hprimesN_p hnodupN (N - n) Sn
        (fun q hq => by
          simp only [Sn, Finset.mem_filter, List.mem_toFinset]
          exact ⟨fun h => h.2, fun hd => ⟨List.mem_map.mpr ⟨q, hq, rfl⟩, hd⟩⟩)
        false cap q₀ hq₀_dvd hq₀_copN
      rw [← heval, ← rosserDivisorSum_const_mul]
      refine rosserDivisorSum_congr primesN (fun d _ => ?_) false cap
      split_ifs <;> ring
    rw [Finset.sum_congr rfl h1, ← rosserDivisorSum_finset_sum]
    refine rosserDivisorSum_congr primesN (fun d _ => ?_) false cap
    unfold progressionSum
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases h1 : q₀ * d ∣ N - n
    · have h2 : q₀ ∣ N - n := dvd_trans (dvd_mul_right q₀ d) h1
      simp [h1, h2]
    · simp [h1]
  have hsplit_rem :
      rosserDivisorSum (fun d => progressionSum mode N (q₀ * d)) false cap primesN =
        modeVolumeX mode (N : ℝ) *
          rosserDivisorSum (fun d => 1 / (Nat.totient (q₀ * d) : ℝ)) false cap primesN +
        rosserDivisorSum (fun d => progressionRem mode N (q₀ * d)) false cap primesN := by
    have hfun : (fun d => progressionSum mode N (q₀ * d)) =
        fun d => modeVolumeX mode (N : ℝ) * (1 / (Nat.totient (q₀ * d) : ℝ)) +
          progressionRem mode N (q₀ * d) := by
      ext d; unfold progressionRem; ring
    rw [hfun, rosserDivisorSum_add, rosserDivisorSum_const_mul]
  -- Step 3: Evaluate main term via `rosserDivisorSum_mult_eq_expectedGap`
  have hgN : ∀ q ∈ primesN, 0 ≤ gAll q.1 ∧ gAll q.1 < 1 := fun q hq => by
    have h3 : (3 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast hprimesN_3 q hq
    refine ⟨div_nonneg zero_le_one (by linarith), ?_⟩
    dsimp [gAll]; rw [div_lt_one (by linarith)]; linarith
  have hmult_tot : ∀ q ∈ primesN, ∀ d : ℕ, Nat.Coprime q.1 d →
      (1 : ℝ) / (Nat.totient (q.1 * d) : ℝ) = gAll q.1 * ((1 : ℝ) / (Nat.totient d : ℝ)) := by
    intro q hq d hcop
    rw [Nat.totient_mul hcop, Nat.totient_prime (hprimesN_p q hq)]
    have h1 : 1 ≤ q.1 := (hprimesN_p q hq).one_le
    rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_one, one_div_mul_one_div]
  have hmain := (rosserDivisorSum_mult_eq_expectedGap gAll primesN hfilt.1 hprimesN_p hnodupN hgN
    (fun d => 1 / (Nat.totient d : ℝ)) q₀ hq₀_copN hmult_tot).1 cap
  have hprod_eq : (primesN.map (fun q => 1 - gAll q.1)).prod = sieveVolume N Z := by
    unfold sieveVolume
    have hmap : (primesN.map (fun q => 1 - gAll q.1)).prod =
        ((primesN.map Prod.fst).map (fun p => 1 - gAll p)).prod := by
      rw [List.map_map]; rfl
    rw [hmap, ← List.prod_toFinset _ hnodupN]
    congr 1; ext p
    simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro hp
      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
      have hqf := List.mem_filter.mp hq
      have hqp := (hprimes q hqf.1).1
      have hqnd : ¬ q.1 ∣ N := of_decide_eq_true hqf.2
      have hqZ := (hcover q.1 hqp hqnd).mpr (List.mem_map.mpr ⟨q, hqf.1, rfl⟩)
      have hfl := (Nat.le_floor_iff (le_trans (Nat.cast_nonneg q.1) hqZ)).mpr hqZ
      exact ⟨by lia, hqp, hqnd⟩
    · rintro ⟨hpfl, hpp, hpnd⟩
      have hpZ : (p : ℝ) ≤ Z := by
        have hZ_nn : 0 ≤ Z := by
          by_contra hneg
          have hfl0 : Nat.floor Z = 0 := Nat.floor_of_nonpos (le_of_not_ge hneg)
          have := hpp.pos; lia
        exact (Nat.le_floor_iff hZ_nn).mp (by lia)
      rcases List.mem_map.mp ((hcover p hpp hpnd).mp hpZ) with ⟨q, hq, rfl⟩
      exact List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hq, decide_eq_true hpnd⟩, rfl⟩
  -- Step 4: Apply `RosserBinDP.rosserExpectedGap_le_one_and_deletion_mono`!
  have hmono := (rosserExpectedGap_le_one_and_deletion_mono
    (g₁ := fun p => if decide (¬ p ∣ N) then gAll p else 0) (g₂ := gAll) allPrimes hsorted
    (fun q hq => by
      have h3 : (3 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast (hprimes q hq).2
      refine ⟨by by_cases h : ¬ q.1 ∣ N <;> simp [h], div_nonneg zero_le_one (by linarith), ?_⟩
      dsimp [gAll]; rw [div_lt_one (by linarith)]; linarith)).1 cap
  rw [rosserExpectedGap_deletion_eq_filter] at hmono
  have hcoeff_nn : 0 ≤ (modeVolumeX mode (N : ℝ) / (Nat.totient q₀ : ℝ)) * sieveVolume N Z :=
    mul_nonneg (div_nonneg (div_nonneg (Nat.cast_nonneg N) (modeNormConst_pos mode).le)
      (Nat.cast_nonneg _)) hVN_pos.le
  have hmain_le :
      modeVolumeX mode (N : ℝ) *
          rosserDivisorSum (fun d => 1 / (Nat.totient (q₀ * d) : ℝ)) false cap primesN ≤
        (modeVolumeX mode (N : ℝ) / (Nat.totient q₀ : ℝ)) * sieveVolume N Z *
          (1 + (rosserExpectedGap gAll allPrimes).1 cap) := by
    rw [hmain, hprod_eq]
    have hmul := mul_le_mul_of_nonneg_left (by linarith : 1 + (rosserExpectedGap gAll primesN).1 cap ≤
      1 + (rosserExpectedGap gAll allPrimes).1 cap) hcoeff_nn
    have hrew : modeVolumeX mode (N : ℝ) *
        (1 / (Nat.totient q₀ : ℝ) * sieveVolume N Z * (1 + (rosserExpectedGap gAll primesN).1 cap)) =
        (modeVolumeX mode (N : ℝ) / (Nat.totient q₀ : ℝ)) * sieveVolume N Z *
          (1 + (rosserExpectedGap gAll primesN).1 cap) := by ring
    linarith
  have hrem_abs : rosserDivisorSum (fun d => progressionRem mode N (q₀ * d)) false cap primesN ≤
      |rosserDivisorSum (fun d => progressionRem mode N (q₀ * d)) false cap primesN| := le_abs_self _
  rw [hexpand, hsplit_rem] at hpoint
  linarith

/-- **Coprime-Restricted Rosser Upper Sieve Identity (`rosser_upper_sieve_bound_coprime`)**:
    splits off `{n < N : ¬ (n, K) = 1}` BEFORE applying `rosser_sandwich` (so indicator ∈ {0, 1},
    costing at most `modeWeightMax * log N * ω(K)` with ZERO `|rosserWeight|` factor!), and applies
    the upper Rosser sieve directly to the `(n, K) = 1` progression sum. -/
theorem rosser_upper_sieve_bound_coprime (mode : WeightMode) {N : ℕ} (heven : Even N)
    (hN : 1 ≤ N) {Z : ℝ}
    {allPrimes : List (ℕ × ℕ)} (hsorted : SortedCosts allPrimes)
    (hprimes : ∀ q ∈ allPrimes, q.1.Prime ∧ 3 ≤ q.1)
    (hnodup : (allPrimes.map Prod.fst).Nodup)
    (hcover : ∀ r : ℕ, r.Prime → ¬ r ∣ N → ((r : ℝ) ≤ Z ↔ r ∈ allPrimes.map Prod.fst))
    {q₀ : ℕ} (hq₀_cop : ∀ q ∈ allPrimes, Nat.Coprime q.1 q₀)
    (cap : ℕ) {K : ℕ} (hK : K ≠ 0) :
    let gAll : ℕ → ℝ := fun p => 1 / ((p : ℝ) - 1)
    let primesN := allPrimes.filter (fun q => decide (¬ q.1 ∣ N))
    sievedVonMangoldtDvd mode N Z q₀ ≤
      modeWeightMax mode * Real.log (N : ℝ) * (K.primeFactors.card : ℝ) +
      (modeVolumeX mode (N : ℝ) / (Nat.totient q₀ : ℝ)) * sieveVolume N Z *
        (1 + (rosserExpectedGap gAll allPrimes).1 cap) +
      |rosserDivisorSum (fun d => progressionRemCoprime mode N K (q₀ * d)) false cap primesN| := by
  intro gAll primesN
  have hVN_pos : 0 < sieveVolume N Z := sieveVolume_pos_of_even heven Z
  have hfilt := sortedCosts_filter (P := fun q => decide (¬ q.1 ∣ N)) hsorted
  have hprimesN_p : ∀ q ∈ primesN, q.1.Prime := fun q hq =>
    (hprimes q (List.mem_of_mem_filter hq)).1
  have hprimesN_3 : ∀ q ∈ primesN, 3 ≤ q.1 := fun q hq =>
    (hprimes q (List.mem_of_mem_filter hq)).2
  have hnodupN : (primesN.map Prod.fst).Nodup :=
    hnodup.sublist (List.filter_sublist.map Prod.fst)
  have hq₀_copN : ∀ q ∈ primesN, Nat.Coprime q.1 q₀ := fun q hq =>
    hq₀_cop q (List.mem_of_mem_filter hq)
  have hsplit_K :
      sievedVonMangoldtDvd mode N Z q₀ ≤
        (∑ n ∈ ((Finset.range N).filter (fun n => Nat.Coprime n K ∧ q₀ ∣ N - n)).filter
          (fun n => ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n),
          vonMangoldtWeight mode N n) +
        modeWeightMax mode * Real.log (N : ℝ) * (K.primeFactors.card : ℝ) := by
    unfold sievedVonMangoldtDvd
    set A := (Finset.range N).filter
      (fun n => q₀ ∣ N - n ∧ ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n)
    have hpart := (Finset.sum_filter_add_sum_filter_not A (fun n => Nat.Coprime n K)
      (fun n => vonMangoldtWeight mode N n)).symm
    have hcop_eq : A.filter (fun n => Nat.Coprime n K) =
        ((Finset.range N).filter (fun n => Nat.Coprime n K ∧ q₀ ∣ N - n)).filter
          (fun n => ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n) := by
      ext n; simp only [A, Finset.mem_filter]; tauto
    have hnot_le : (∑ n ∈ A.filter (fun n => ¬ Nat.Coprime n K), vonMangoldtWeight mode N n) ≤
        ∑ n ∈ (Finset.range N).filter (fun n => ¬ Nat.Coprime n K), vonMangoldtWeight mode N n := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro n hn; simp only [A, Finset.mem_filter] at hn ⊢; exact ⟨hn.1.1, hn.2⟩
      · intro n hn _; exact vonMangoldtWeight_nonneg mode (Finset.mem_range.mp (Finset.mem_filter.mp hn).1).le
    rw [hpart, hcop_eq]
    exact add_le_add le_rfl (hnot_le.trans (sum_vonMangoldtWeight_not_coprime_le mode hN hK))
  have hpoint :
      (∑ n ∈ ((Finset.range N).filter (fun n => Nat.Coprime n K ∧ q₀ ∣ N - n)).filter
        (fun n => ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n),
        vonMangoldtWeight mode N n) ≤
      ∑ n ∈ (Finset.range N).filter (fun n => Nat.Coprime n K ∧ q₀ ∣ N - n),
        vonMangoldtWeight mode N n *
          (rosserWeight false cap primesN ((primesN.map Prod.fst).toFinset.filter (fun p => p ∣ N - n)) : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun n hn => ?_
    have hnN : n ≤ N := (Finset.mem_range.mp (Finset.mem_filter.mp hn).1).le
    have hw_nn : 0 ≤ vonMangoldtWeight mode N n := vonMangoldtWeight_nonneg mode hnN
    set Sn := (primesN.map Prod.fst).toFinset.filter (fun p => p ∣ N - n)
    have hsand := (rosser_sandwich primesN hfilt.1 Sn).1 cap
    have hind_eq : (unsievedIndicator primesN Sn : ℝ) =
        if ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n then 1 else 0 := by
      unfold unsievedIndicator
      rw [Int.cast_ite, Int.cast_one, Int.cast_zero]
      congr 1; apply propext; constructor
      · intro h r hr hrN hrZ hrdvd
        rcases List.mem_map.mp ((hcover r hr hrN).mp hrZ) with ⟨q, hq, rfl⟩
        have hqN : q ∈ primesN := List.mem_filter.mpr ⟨hq, decide_eq_true hrN⟩
        exact h q hqN (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨q, hqN, rfl⟩), hrdvd⟩)
      · intro h q hq hqSn
        have hq_all := List.mem_filter.mp hq
        have hq_ndvd : ¬ q.1 ∣ N := of_decide_eq_true hq_all.2
        have hq_prime : q.1.Prime := (hprimes q hq_all.1).1
        have hq_leZ : (q.1 : ℝ) ≤ Z := (hcover q.1 hq_prime hq_ndvd).mpr (List.mem_map.mpr ⟨q, hq_all.1, rfl⟩)
        exact h q.1 hq_prime hq_ndvd hq_leZ (Finset.mem_filter.mp hqSn).2
    have hsandR : (if ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n then (1 : ℝ) else 0) ≤
        (rosserWeight false cap primesN Sn : ℝ) := by
      rw [← hind_eq]; exact_mod_cast hsand
    calc (if ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n then vonMangoldtWeight mode N n else 0)
        = vonMangoldtWeight mode N n *
            (if ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n then (1 : ℝ) else 0) := by
          split_ifs <;> ring
      _ ≤ vonMangoldtWeight mode N n * (rosserWeight false cap primesN Sn : ℝ) :=
          mul_le_mul_of_nonneg_left hsandR hw_nn
  have hexpand :
      (∑ n ∈ (Finset.range N).filter (fun n => Nat.Coprime n K ∧ q₀ ∣ N - n),
        vonMangoldtWeight mode N n *
          (rosserWeight false cap primesN ((primesN.map Prod.fst).toFinset.filter (fun p => p ∣ N - n)) : ℝ)) =
      rosserDivisorSum (fun d => progressionSumCoprime mode N K (q₀ * d)) false cap primesN := by
    have h1 : ∀ n ∈ (Finset.range N).filter (fun n => Nat.Coprime n K ∧ q₀ ∣ N - n),
        vonMangoldtWeight mode N n *
          (rosserWeight false cap primesN ((primesN.map Prod.fst).toFinset.filter (fun p => p ∣ N - n)) : ℝ) =
        rosserDivisorSum (fun d => if q₀ * d ∣ N - n then vonMangoldtWeight mode N n else 0) false cap primesN := by
      intro n hn
      have hq₀_dvd : q₀ ∣ N - n := (Finset.mem_filter.mp hn).2.2
      set Sn := (primesN.map Prod.fst).toFinset.filter (fun p => p ∣ N - n)
      have heval := rosserDivisorSum_eval_eq_rosserWeight primesN hprimesN_p hnodupN (N - n) Sn
        (fun q hq => by
          simp only [Sn, Finset.mem_filter, List.mem_toFinset]
          exact ⟨fun h => h.2, fun hd => ⟨List.mem_map.mpr ⟨q, hq, rfl⟩, hd⟩⟩)
        false cap q₀ hq₀_dvd hq₀_copN
      rw [← heval, ← rosserDivisorSum_const_mul]
      refine rosserDivisorSum_congr primesN (fun d _ => ?_) false cap
      split_ifs <;> ring
    rw [Finset.sum_congr rfl h1, ← rosserDivisorSum_finset_sum]
    refine rosserDivisorSum_congr primesN (fun d _ => ?_) false cap
    unfold progressionSumCoprime
    rw [← Finset.sum_filter]
    congr 1; ext n; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hnr, hnc, _⟩, hqd⟩; exact ⟨hnr, hnc, hqd⟩
    · rintro ⟨hnr, hnc, hqd⟩; exact ⟨⟨hnr, hnc, dvd_trans (dvd_mul_right q₀ d) hqd⟩, hqd⟩
  have hsplit_rem :
      rosserDivisorSum (fun d => progressionSumCoprime mode N K (q₀ * d)) false cap primesN =
        modeVolumeX mode (N : ℝ) * rosserDivisorSum (fun d => 1 / (Nat.totient (q₀ * d) : ℝ)) false cap primesN +
        rosserDivisorSum (fun d => progressionRemCoprime mode N K (q₀ * d)) false cap primesN := by
    have hfun : (fun d => progressionSumCoprime mode N K (q₀ * d)) =
        fun d => modeVolumeX mode (N : ℝ) * (1 / (Nat.totient (q₀ * d) : ℝ)) + progressionRemCoprime mode N K (q₀ * d) := by
      ext d; unfold progressionRemCoprime; ring
    rw [hfun, rosserDivisorSum_add, rosserDivisorSum_const_mul]
  -- Step 3: Evaluate main term via `rosserDivisorSum_mult_eq_expectedGap`
  have hgN : ∀ q ∈ primesN, 0 ≤ gAll q.1 ∧ gAll q.1 < 1 := fun q hq => by
    have h3 : (3 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast hprimesN_3 q hq
    refine ⟨div_nonneg zero_le_one (by linarith), ?_⟩
    dsimp [gAll]; rw [div_lt_one (by linarith)]; linarith
  have hmult_tot : ∀ q ∈ primesN, ∀ d : ℕ, Nat.Coprime q.1 d →
      (1 : ℝ) / (Nat.totient (q.1 * d) : ℝ) = gAll q.1 * ((1 : ℝ) / (Nat.totient d : ℝ)) := by
    intro q hq d hcop
    rw [Nat.totient_mul hcop, Nat.totient_prime (hprimesN_p q hq)]
    have h1 : 1 ≤ q.1 := (hprimesN_p q hq).one_le
    rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_one, one_div_mul_one_div]
  have hmain := (rosserDivisorSum_mult_eq_expectedGap gAll primesN hfilt.1 hprimesN_p hnodupN hgN
    (fun d => 1 / (Nat.totient d : ℝ)) q₀ hq₀_copN hmult_tot).1 cap
  have hprod_eq : (primesN.map (fun q => 1 - gAll q.1)).prod = sieveVolume N Z := by
    unfold sieveVolume
    have hmap : (primesN.map (fun q => 1 - gAll q.1)).prod =
        ((primesN.map Prod.fst).map (fun p => 1 - gAll p)).prod := by
      rw [List.map_map]; rfl
    rw [hmap, ← List.prod_toFinset _ hnodupN]
    congr 1; ext p
    simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro hp
      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
      have hqf := List.mem_filter.mp hq
      have hqp := (hprimes q hqf.1).1
      have hqnd : ¬ q.1 ∣ N := of_decide_eq_true hqf.2
      have hqZ := (hcover q.1 hqp hqnd).mpr (List.mem_map.mpr ⟨q, hqf.1, rfl⟩)
      have hfl := (Nat.le_floor_iff (le_trans (Nat.cast_nonneg q.1) hqZ)).mpr hqZ
      exact ⟨by lia, hqp, hqnd⟩
    · rintro ⟨hpfl, hpp, hpnd⟩
      have hpZ : (p : ℝ) ≤ Z := by
        have hZ_nn : 0 ≤ Z := by
          by_contra hneg
          have hfl0 : Nat.floor Z = 0 := Nat.floor_of_nonpos (le_of_not_ge hneg)
          have := hpp.pos; lia
        exact (Nat.le_floor_iff hZ_nn).mp (by lia)
      rcases List.mem_map.mp ((hcover p hpp hpnd).mp hpZ) with ⟨q, hq, rfl⟩
      exact List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hq, decide_eq_true hpnd⟩, rfl⟩
  -- Step 4: Apply `RosserBinDP.rosserExpectedGap_le_one_and_deletion_mono`!
  have hmono := (rosserExpectedGap_le_one_and_deletion_mono
    (g₁ := fun p => if decide (¬ p ∣ N) then gAll p else 0) (g₂ := gAll) allPrimes hsorted
    (fun q hq => by
      have h3 : (3 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast (hprimes q hq).2
      refine ⟨by by_cases h : ¬ q.1 ∣ N <;> simp [h], div_nonneg zero_le_one (by linarith), ?_⟩
      dsimp [gAll]; rw [div_lt_one (by linarith)]; linarith)).1 cap
  rw [rosserExpectedGap_deletion_eq_filter] at hmono
  have hcoeff_nn : 0 ≤ (modeVolumeX mode (N : ℝ) / (Nat.totient q₀ : ℝ)) * sieveVolume N Z :=
    mul_nonneg (div_nonneg (div_nonneg (Nat.cast_nonneg N) (modeNormConst_pos mode).le)
      (Nat.cast_nonneg _)) hVN_pos.le
  have hmain_le :
      modeVolumeX mode (N : ℝ) *
          rosserDivisorSum (fun d => 1 / (Nat.totient (q₀ * d) : ℝ)) false cap primesN ≤
        (modeVolumeX mode (N : ℝ) / (Nat.totient q₀ : ℝ)) * sieveVolume N Z *
          (1 + (rosserExpectedGap gAll allPrimes).1 cap) := by
    rw [hmain, hprod_eq]
    have hmul := mul_le_mul_of_nonneg_left (by linarith : 1 + (rosserExpectedGap gAll primesN).1 cap ≤
      1 + (rosserExpectedGap gAll allPrimes).1 cap) hcoeff_nn
    have hrew : modeVolumeX mode (N : ℝ) *
        (1 / (Nat.totient q₀ : ℝ) * sieveVolume N Z * (1 + (rosserExpectedGap gAll primesN).1 cap)) =
        (modeVolumeX mode (N : ℝ) / (Nat.totient q₀ : ℝ)) * sieveVolume N Z *
          (1 + (rosserExpectedGap gAll primesN).1 cap) := by ring
    linarith
  have hrem_abs : rosserDivisorSum (fun d => progressionRemCoprime mode N K (q₀ * d)) false cap primesN ≤
      |rosserDivisorSum (fun d => progressionRemCoprime mode N K (q₀ * d)) false cap primesN| := le_abs_self _
  rw [hexpand, hsplit_rem] at hpoint
  linarith


/-! ### Part 4B: `OddStoppingTree` Exact Divisor-Sum, Expectation Identity & Rigor Fix #1 -/

mutual
/-- Linear divisor-sum functional corresponding to `OddStoppingTree.evalTree`. -/
def treeDivisorSum (ps : ℕ → ℕ) (f : ℕ → ℝ) : OddStoppingTree → ℝ
  | .evenNode accepted => f 1 - treeDivisorSumAccepted ps f accepted

def treeDivisorSumAccepted (ps : ℕ → ℕ) (f : ℕ → ℝ) : List (ℕ × List OddStoppingTree) → ℝ
  | [] => 0
  | (j, subs) :: rest =>
    (f (ps j) - treeDivisorSumSubs ps (fun d => f (ps j * d)) 0 subs) +
      treeDivisorSumAccepted ps f rest

def treeDivisorSumSubs (ps : ℕ → ℕ) (f : ℕ → ℝ) (k : ℕ) : List OddStoppingTree → ℝ
  | [] => 0
  | sub :: rest =>
    treeDivisorSum ps (fun d => f (ps k * d)) sub + treeDivisorSumSubs ps f (k + 1) rest
end

mutual
theorem treeDivisorSum_zero (ps : ℕ → ℕ) : ∀ T : OddStoppingTree,
    treeDivisorSum ps (fun _ => 0) T = 0
  | .evenNode accepted => by simp [treeDivisorSum, treeDivisorSumAccepted_zero ps accepted]

theorem treeDivisorSumAccepted_zero (ps : ℕ → ℕ) : ∀ acc : List (ℕ × List OddStoppingTree),
    treeDivisorSumAccepted ps (fun _ => 0) acc = 0
  | [] => rfl
  | (_, subs) :: rest => by
    simp [treeDivisorSumAccepted, treeDivisorSumSubs_zero ps 0 subs, treeDivisorSumAccepted_zero ps rest]

theorem treeDivisorSumSubs_zero (ps : ℕ → ℕ) (k : ℕ) : ∀ subs : List OddStoppingTree,
    treeDivisorSumSubs ps (fun _ => 0) k subs = 0
  | [] => rfl
  | sub :: rest => by
    simp [treeDivisorSumSubs, treeDivisorSum_zero ps sub, treeDivisorSumSubs_zero ps (k + 1) rest]
end

mutual
theorem treeDivisorSum_add (ps : ℕ → ℕ) (f₁ f₂ : ℕ → ℝ) : ∀ T : OddStoppingTree,
    treeDivisorSum ps (fun d => f₁ d + f₂ d) T =
      treeDivisorSum ps f₁ T + treeDivisorSum ps f₂ T
  | .evenNode accepted => by
    simp only [treeDivisorSum, treeDivisorSumAccepted_add ps f₁ f₂ accepted]; ring

theorem treeDivisorSumAccepted_add (ps : ℕ → ℕ) (f₁ f₂ : ℕ → ℝ) :
    ∀ acc : List (ℕ × List OddStoppingTree),
    treeDivisorSumAccepted ps (fun d => f₁ d + f₂ d) acc =
      treeDivisorSumAccepted ps f₁ acc + treeDivisorSumAccepted ps f₂ acc
  | [] => by simp [treeDivisorSumAccepted]
  | (j, subs) :: rest => by
    simp only [treeDivisorSumAccepted,
      treeDivisorSumSubs_add ps (fun d => f₁ (ps j * d)) (fun d => f₂ (ps j * d)) 0 subs,
      treeDivisorSumAccepted_add ps f₁ f₂ rest]
    ring

theorem treeDivisorSumSubs_add (ps : ℕ → ℕ) (f₁ f₂ : ℕ → ℝ) (k : ℕ) :
    ∀ subs : List OddStoppingTree,
    treeDivisorSumSubs ps (fun d => f₁ d + f₂ d) k subs =
      treeDivisorSumSubs ps f₁ k subs + treeDivisorSumSubs ps f₂ k subs
  | [] => by simp [treeDivisorSumSubs]
  | sub :: rest => by
    simp only [treeDivisorSumSubs,
      treeDivisorSum_add ps (fun d => f₁ (ps k * d)) (fun d => f₂ (ps k * d)) sub,
      treeDivisorSumSubs_add ps f₁ f₂ (k + 1) rest]
    ring
end

mutual
theorem treeDivisorSum_const_mul (ps : ℕ → ℕ) (c : ℝ) (f : ℕ → ℝ) : ∀ T : OddStoppingTree,
    treeDivisorSum ps (fun d => c * f d) T = c * treeDivisorSum ps f T
  | .evenNode accepted => by
    simp only [treeDivisorSum, treeDivisorSumAccepted_const_mul ps c f accepted]; ring

theorem treeDivisorSumAccepted_const_mul (ps : ℕ → ℕ) (c : ℝ) (f : ℕ → ℝ) :
    ∀ acc : List (ℕ × List OddStoppingTree),
    treeDivisorSumAccepted ps (fun d => c * f d) acc = c * treeDivisorSumAccepted ps f acc
  | [] => by simp [treeDivisorSumAccepted]
  | (j, subs) :: rest => by
    simp only [treeDivisorSumAccepted,
      treeDivisorSumSubs_const_mul ps c (fun d => f (ps j * d)) 0 subs,
      treeDivisorSumAccepted_const_mul ps c f rest]
    ring

theorem treeDivisorSumSubs_const_mul (ps : ℕ → ℕ) (c : ℝ) (f : ℕ → ℝ) (k : ℕ) :
    ∀ subs : List OddStoppingTree,
    treeDivisorSumSubs ps (fun d => c * f d) k subs = c * treeDivisorSumSubs ps f k subs
  | [] => by simp [treeDivisorSumSubs]
  | sub :: rest => by
    simp only [treeDivisorSumSubs,
      treeDivisorSum_const_mul ps c (fun d => f (ps k * d)) sub,
      treeDivisorSumSubs_const_mul ps c f (k + 1) rest]
    ring
end

theorem treeDivisorSum_finset_sum {ι : Type*} (ps : ℕ → ℕ) (s : Finset ι) (F : ι → ℕ → ℝ)
    (T : OddStoppingTree) :
    treeDivisorSum ps (fun d => ∑ x ∈ s, F x d) T = ∑ x ∈ s, treeDivisorSum ps (F x) T := by
  induction s using Finset.induction_on with
  | empty => simp [treeDivisorSum_zero]
  | @insert a s ha ih =>
    have heq : (fun d => ∑ x ∈ insert a s, F x d) = fun d => F a d + ∑ x ∈ s, F x d := by
      ext d; exact Finset.sum_insert ha
    rw [heq, treeDivisorSum_add, ih, Finset.sum_insert ha]

mutual
private theorem treeDivisorSum_congr (ps : ℕ → ℕ) :
    ∀ (T : OddStoppingTree) (limitIdx : ℕ) (f₁ f₂ : ℕ → ℝ),
      OddStoppingTree.checkWellFormed limitIdx T = true →
      (∀ d : ℕ, d ∣ (∏ i ∈ Finset.range limitIdx, ps i) → f₁ d = f₂ d) →
      treeDivisorSum ps f₁ T = treeDivisorSum ps f₂ T
  | .evenNode accepted, limitIdx, f₁, f₂, hwf, hcongr => by
    simp only [OddStoppingTree.checkWellFormed, Bool.and_eq_true] at hwf
    simp only [treeDivisorSum]
    rw [hcongr 1 (one_dvd _), treeDivisorSumAccepted_congr ps accepted limitIdx f₁ f₂ hwf.2 hcongr]

private theorem treeDivisorSumAccepted_congr (ps : ℕ → ℕ) :
    ∀ (acc : List (ℕ × List OddStoppingTree)) (limitIdx : ℕ) (f₁ f₂ : ℕ → ℝ),
      OddStoppingTree.checkAccepted limitIdx acc = true →
      (∀ d : ℕ, d ∣ (∏ i ∈ Finset.range limitIdx, ps i) → f₁ d = f₂ d) →
      treeDivisorSumAccepted ps f₁ acc = treeDivisorSumAccepted ps f₂ acc
  | [], _, _, _, _, _ => rfl
  | (j, subs) :: rest, limitIdx, f₁, f₂, hacc, hcongr => by
    simp only [OddStoppingTree.checkAccepted, Bool.and_eq_true, decide_eq_true_eq] at hacc
    obtain ⟨⟨⟨hjlt, hlen⟩, hsubs⟩, hrest⟩ := hacc
    have hpsj_dvd : ps j ∣ ∏ i ∈ Finset.range limitIdx, ps i :=
      Finset.dvd_prod_of_mem ps (Finset.mem_range.mpr hjlt)
    have hmul_congr : ∀ d : ℕ, d ∣ (∏ i ∈ Finset.range j, ps i) → f₁ (ps j * d) = f₂ (ps j * d) := by
      intro d hd
      apply hcongr (ps j * d)
      have hsplit : (∏ i ∈ Finset.range (j + 1), ps i) ∣ ∏ i ∈ Finset.range limitIdx, ps i :=
        Finset.prod_dvd_prod_of_subset _ _ ps (Finset.range_mono (Nat.succ_le_of_lt hjlt))
      rw [Finset.prod_range_succ, mul_comm] at hsplit
      exact dvd_trans (mul_dvd_mul_left (ps j) hd) hsplit
    simp only [treeDivisorSumAccepted]
    rw [hcongr (ps j) hpsj_dvd,
      treeDivisorSumSubs_congr ps subs 0 j (fun d => f₁ (ps j * d)) (fun d => f₂ (ps j * d))
        (by lia) hsubs hmul_congr,
      treeDivisorSumAccepted_congr ps rest limitIdx f₁ f₂ hrest hcongr]

private theorem treeDivisorSumSubs_congr (ps : ℕ → ℕ) :
    ∀ (subs : List OddStoppingTree) (k bound : ℕ) (f₁ f₂ : ℕ → ℝ),
      k + subs.length ≤ bound →
      OddStoppingTree.checkSubs k subs = true →
      (∀ d : ℕ, d ∣ (∏ i ∈ Finset.range bound, ps i) → f₁ d = f₂ d) →
      treeDivisorSumSubs ps f₁ k subs = treeDivisorSumSubs ps f₂ k subs
  | [], _, _, _, _, _, _, _ => rfl
  | sub :: rest, k, bound, f₁, f₂, hle, hsubs, hcongr => by
    simp only [List.length_cons] at hle
    simp only [OddStoppingTree.checkSubs, Bool.and_eq_true] at hsubs
    have hmul_congr : ∀ d : ℕ, d ∣ (∏ i ∈ Finset.range k, ps i) → f₁ (ps k * d) = f₂ (ps k * d) := by
      intro d hd
      apply hcongr (ps k * d)
      have hsplit : (∏ i ∈ Finset.range (k + 1), ps i) ∣ ∏ i ∈ Finset.range bound, ps i :=
        Finset.prod_dvd_prod_of_subset _ _ ps (Finset.range_mono (by lia))
      rw [Finset.prod_range_succ, mul_comm] at hsplit
      exact dvd_trans (mul_dvd_mul_left (ps k) hd) hsplit
    simp only [treeDivisorSumSubs]
    rw [treeDivisorSum_congr ps sub k (fun d => f₁ (ps k * d)) (fun d => f₂ (ps k * d)) hsubs.1 hmul_congr,
      treeDivisorSumSubs_congr ps rest (k + 1) bound f₁ f₂ (by lia) hsubs.2 hcongr]
end

mutual
private theorem treeDivisorSum_eval_aux (ps : ℕ → ℕ) (N m : ℕ) (S : Finset ℕ) (M : ℕ)
    (hp : ∀ i < M, (ps i).Prime) (hinj : ∀ i < M, ∀ j < M, i ≠ j → ps i ≠ ps j)
    (hS : ∀ i < M, i ∈ S ↔ (¬ ps i ∣ N ∧ ps i ∣ m)) :
    ∀ (T : OddStoppingTree) (limitIdx base : ℕ),
      limitIdx ≤ M → OddStoppingTree.checkWellFormed limitIdx T = true →
      base ∣ m → (∀ i < limitIdx, Nat.Coprime (ps i) base) →
      treeDivisorSum ps (fun d => if Nat.Coprime d N ∧ base * d ∣ m then (1 : ℝ) else 0) T =
        (OddStoppingTree.evalTree S T : ℝ)
  | .evenNode accepted, limitIdx, base, hle, hwf, hbase, hcop => by
    simp only [OddStoppingTree.checkWellFormed, Bool.and_eq_true] at hwf
    simp only [treeDivisorSum, OddStoppingTree.evalTree, mul_one, Int.cast_sub, Int.cast_one]
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨Nat.coprime_one_left N, hbase⟩),
      treeDivisorSumAccepted_eval_aux ps N m S M hp hinj hS accepted limitIdx base hle hwf.2 hbase hcop]

private theorem treeDivisorSumAccepted_eval_aux (ps : ℕ → ℕ) (N m : ℕ) (S : Finset ℕ) (M : ℕ)
    (hp : ∀ i < M, (ps i).Prime) (hinj : ∀ i < M, ∀ j < M, i ≠ j → ps i ≠ ps j)
    (hS : ∀ i < M, i ∈ S ↔ (¬ ps i ∣ N ∧ ps i ∣ m)) :
    ∀ (acc : List (ℕ × List OddStoppingTree)) (limitIdx base : ℕ),
      limitIdx ≤ M → OddStoppingTree.checkAccepted limitIdx acc = true →
      base ∣ m → (∀ i < limitIdx, Nat.Coprime (ps i) base) →
      treeDivisorSumAccepted ps (fun d => if Nat.Coprime d N ∧ base * d ∣ m then (1 : ℝ) else 0) acc =
        (OddStoppingTree.evalAccepted S acc : ℝ)
  | [], _, _, _, _, _, _ => by simp [treeDivisorSumAccepted, OddStoppingTree.evalAccepted]
  | (j, subs) :: rest, limitIdx, base, hle, hacc, hbase, hcop => by
    simp only [OddStoppingTree.checkAccepted, Bool.and_eq_true, decide_eq_true_eq] at hacc
    obtain ⟨⟨⟨hjlt, hlen⟩, hsubs⟩, hrest⟩ := hacc
    have hjM : j < M := lt_of_lt_of_le hjlt hle
    have hpj : (ps j).Prime := hp j hjM
    have hcop_j : Nat.Coprime (ps j) base := hcop j hjlt
    simp only [treeDivisorSumAccepted, OddStoppingTree.evalAccepted, Int.cast_add]
    rw [treeDivisorSumAccepted_eval_aux ps N m S M hp hinj hS rest limitIdx base hle hrest hbase hcop]
    congr 1
    by_cases hjS : j ∈ S
    · obtain ⟨hndN, hjdvd⟩ := (hS j hjM).mp hjS
      have hcopN : Nat.Coprime (ps j) N := hpj.coprime_iff_not_dvd.mpr hndN
      have hbd : base * ps j ∣ m := hcop_j.symm.mul_dvd_of_dvd_of_dvd hbase hjdvd
      have hcop_sub : ∀ i < j, Nat.Coprime (ps i) (base * ps j) := fun i hi => by
        have hpi := hp i (lt_trans hi hjM)
        have hne := hinj i (lt_trans hi hjM) j hjM (Nat.ne_of_lt hi)
        exact (hcop i (lt_trans hi hjlt)).mul_right
          (hpi.coprime_iff_not_dvd.mpr fun hd => hne ((Nat.prime_dvd_prime_iff_eq hpi hpj).mp hd))
      have hrew : (fun d => if Nat.Coprime (ps j * d) N ∧ base * (ps j * d) ∣ m then (1 : ℝ) else 0) =
          fun d => if Nat.Coprime d N ∧ (base * ps j) * d ∣ m then (1 : ℝ) else 0 := by
        ext d
        have hc : Nat.Coprime (ps j * d) N ↔ Nat.Coprime d N :=
          ⟨fun h => (Nat.coprime_mul_iff_left.mp h).2, fun h => hcopN.mul_left h⟩
        simp only [hc, mul_assoc]
      simp only [hjS, ↓reduceIte, Int.cast_sub, Int.cast_one]
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hcopN, hbd⟩), hrew,
        treeDivisorSumSubs_eval_aux ps N m S M hp hinj hS subs 0 j (base * ps j)
        (by lia) (by lia) hsubs hbd hcop_sub]
    · have hnot : ¬ (Nat.Coprime (ps j) N ∧ base * ps j ∣ m) := by
        rintro ⟨hcN, hbd⟩
        apply hjS
        refine (hS j hjM).mpr ⟨fun hd => ?_, dvd_trans (dvd_mul_left (ps j) base) hbd⟩
        exact (hpj.coprime_iff_not_dvd.mp hcN) hd
      have hzero : (fun d => if Nat.Coprime (ps j * d) N ∧ base * (ps j * d) ∣ m then (1 : ℝ) else 0) =
          fun _ => 0 := by
        ext d
        have hf : ¬ (Nat.Coprime (ps j * d) N ∧ base * (ps j * d) ∣ m) := by
          rintro ⟨hcN, hbd⟩
          exact hnot ⟨(Nat.coprime_mul_iff_left.mp hcN).1,
            dvd_trans ⟨d, by ring⟩ hbd⟩
        simp [hf]
      simp only [hjS, hnot, ↓reduceIte, Int.cast_zero]
      rw [hzero, treeDivisorSumSubs_zero, sub_zero]

private theorem treeDivisorSumSubs_eval_aux (ps : ℕ → ℕ) (N m : ℕ) (S : Finset ℕ) (M : ℕ)
    (hp : ∀ i < M, (ps i).Prime) (hinj : ∀ i < M, ∀ j < M, i ≠ j → ps i ≠ ps j)
    (hS : ∀ i < M, i ∈ S ↔ (¬ ps i ∣ N ∧ ps i ∣ m)) :
    ∀ (subs : List OddStoppingTree) (k bound base : ℕ),
      bound ≤ M → k + subs.length ≤ bound → OddStoppingTree.checkSubs k subs = true →
      base ∣ m → (∀ i < bound, Nat.Coprime (ps i) base) →
      treeDivisorSumSubs ps (fun d => if Nat.Coprime d N ∧ base * d ∣ m then (1 : ℝ) else 0) k subs =
        (OddStoppingTree.evalSubs S k subs : ℝ)
  | [], _, _, _, _, _, _, _, _ => by simp [treeDivisorSumSubs, OddStoppingTree.evalSubs]
  | sub :: rest, k, bound, base, hbm, hle, hsubs, hbase, hcop => by
    simp only [List.length_cons] at hle
    simp only [OddStoppingTree.checkSubs, Bool.and_eq_true] at hsubs
    have hkb : k < bound := by lia
    have hkM : k < M := lt_of_lt_of_le hkb hbm
    have hpk : (ps k).Prime := hp k hkM
    have hcop_k : Nat.Coprime (ps k) base := hcop k hkb
    simp only [treeDivisorSumSubs, OddStoppingTree.evalSubs, Int.cast_add]
    rw [treeDivisorSumSubs_eval_aux ps N m S M hp hinj hS rest (k + 1) bound base hbm (by lia) hsubs.2 hbase hcop]
    congr 1
    by_cases hkS : k ∈ S
    · obtain ⟨hndN, hkdvd⟩ := (hS k hkM).mp hkS
      have hcopN : Nat.Coprime (ps k) N := hpk.coprime_iff_not_dvd.mpr hndN
      have hbd : base * ps k ∣ m := hcop_k.symm.mul_dvd_of_dvd_of_dvd hbase hkdvd
      have hcop_sub : ∀ i < k, Nat.Coprime (ps i) (base * ps k) := fun i hi => by
        have hpi := hp i (lt_trans hi hkM)
        have hne := hinj i (lt_trans hi hkM) k hkM (Nat.ne_of_lt hi)
        exact (hcop i (lt_trans hi hkb)).mul_right
          (hpi.coprime_iff_not_dvd.mpr fun hd => hne ((Nat.prime_dvd_prime_iff_eq hpi hpk).mp hd))
      have hrew : (fun d => if Nat.Coprime (ps k * d) N ∧ base * (ps k * d) ∣ m then (1 : ℝ) else 0) =
          fun d => if Nat.Coprime d N ∧ (base * ps k) * d ∣ m then (1 : ℝ) else 0 := by
        ext d
        have hc : Nat.Coprime (ps k * d) N ↔ Nat.Coprime d N :=
          ⟨fun h => (Nat.coprime_mul_iff_left.mp h).2, fun h => hcopN.mul_left h⟩
        simp only [hc, mul_assoc]
      simp only [hkS, ↓reduceIte]
      rw [hrew, treeDivisorSum_eval_aux ps N m S M hp hinj hS sub k (base * ps k)
        (le_of_lt hkM) hsubs.1 hbd hcop_sub]
    · have hzero : (fun d => if Nat.Coprime (ps k * d) N ∧ base * (ps k * d) ∣ m then (1 : ℝ) else 0) =
          fun _ => 0 := by
        ext d
        have hf : ¬ (Nat.Coprime (ps k * d) N ∧ base * (ps k * d) ∣ m) := by
          rintro ⟨hcN, hbd⟩
          apply hkS
          refine (hS k hkM).mpr ⟨fun hd => (hpk.coprime_iff_not_dvd.mp (Nat.coprime_mul_iff_left.mp hcN).1) hd,
            dvd_trans ⟨base * d, by ring⟩ hbd⟩
        simp [hf]
      simp only [hkS, ↓reduceIte, Int.cast_zero]
      rw [hzero, treeDivisorSum_zero]
end

private theorem prod_sub_telescope (g : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range m, g k * (∏ i ∈ Finset.range k, (1 - g i)) =
      1 - ∏ i ∈ Finset.range m, (1 - g i) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ, ih]
    ring

private theorem prod_range_mul_Ico (f : ℕ → ℝ) {j m : ℕ} (hjm : j ≤ m) :
    (∏ k ∈ Finset.range j, f k) * (∏ k ∈ Finset.Ico j m, f k) =
      ∏ k ∈ Finset.range m, f k := by
  rw [← Finset.prod_union]
  · congr 1
    ext k
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    lia
  · rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2
    lia

mutual
private theorem treeDivisorSum_mult_aux (ps : ℕ → ℕ) (g : ℕ → ℝ) (totalPrimes : ℕ)
    (hp : ∀ i < totalPrimes, (ps i).Prime)
    (hinj : ∀ i < totalPrimes, ∀ j < totalPrimes, i ≠ j → ps i ≠ ps j)
    (hg : ∀ i < totalPrimes, 0 ≤ g i ∧ g i < 1) :
    ∀ (T : OddStoppingTree) (limitIdx : ℕ) (h : ℕ → ℝ),
      limitIdx ≤ totalPrimes → OddStoppingTree.checkWellFormed limitIdx T = true →
      (∀ i < limitIdx, ∀ d : ℕ, d ∣ (∏ k ∈ Finset.range i, ps k) → h (ps i * d) = g i * h d) →
      treeDivisorSum ps h T =
        h 1 * ((∏ k ∈ Finset.range limitIdx, (1 - g k)) +
          (∏ k ∈ Finset.range totalPrimes, (1 - g k)) *
            OddStoppingTree.normalizedTreeGap g totalPrimes limitIdx T)
  | .evenNode accepted, limitIdx, h, hle, hwf, hmult => by
    simp only [OddStoppingTree.checkWellFormed, Bool.and_eq_true] at hwf
    have hnodup : (accepted.map Prod.fst).Nodup := OddStoppingTree.nodup_of_distinctNat _ hwf.1
    have hbound : ∀ j ∈ accepted.map Prod.fst, j < limitIdx :=
      OddStoppingTree.bound_of_checkAccepted accepted limitIdx hwf.2
    rw [treeDivisorSum, OddStoppingTree.normalizedTreeGap,
      treeDivisorSumAccepted_mult_aux ps g totalPrimes hp hinj hg accepted limitIdx h hle hwf.2 hmult]
    -- Combine `1 - ∑_{j ∈ acc} g j * V(j)` using `prod_sub_telescope` and `localRejectedGap`!
    set accIdx := accepted.map Prod.fst
    set V := fun r => ∏ k ∈ Finset.range r, (1 - g k)
    have hVm_loc :
        V totalPrimes * OddStoppingTree.localRejectedGap g totalPrimes limitIdx accIdx =
          ∑ j ∈ Finset.range limitIdx, if !(accIdx.contains j) then g j * V j else 0 := by
      unfold OddStoppingTree.localRejectedGap
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjtot : j < totalPrimes := lt_of_lt_of_le (Finset.mem_range.mp hj) hle
      cases accIdx.contains j
      · simp only [Bool.not_false, ↓reduceIte]
        have hIco_pos : 0 < ∏ k ∈ Finset.Ico j totalPrimes, (1 - g k) :=
          Finset.prod_pos fun k hk => by linarith [(hg k (Finset.mem_Ico.mp hk).2).2]
        have hfac : V totalPrimes = V j * ∏ k ∈ Finset.Ico j totalPrimes, (1 - g k) :=
          (prod_range_mul_Ico (fun k => 1 - g k) hjtot.le).symm
        rw [hfac]
        field_simp [hIco_pos.ne']
      · simp
    have hpart :
        (accIdx.map (fun j => g j * V j)).sum +
          (∑ j ∈ Finset.range limitIdx, if !(accIdx.contains j) then g j * V j else 0) =
          1 - V limitIdx := by
      rw [← prod_sub_telescope g limitIdx]
      have hacc_fin : (accIdx.map (fun j => g j * V j)).sum =
          ∑ j ∈ accIdx.toFinset, g j * V j := (List.sum_toFinset _ hnodup).symm
      rw [hacc_fin]
      have hsplit : (∑ j ∈ Finset.range limitIdx, g j * V j) =
          (∑ j ∈ Finset.range limitIdx, if !(accIdx.contains j) then g j * V j else 0) +
          (∑ j ∈ Finset.range limitIdx, if accIdx.contains j then g j * V j else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by cases accIdx.contains j <;> simp
      have hin : (∑ j ∈ Finset.range limitIdx, if accIdx.contains j then g j * V j else 0) =
          ∑ j ∈ accIdx.toFinset, g j * V j := by
        rw [← Finset.sum_filter]
        congr 1; ext j
        simp only [Finset.mem_filter, Finset.mem_range, List.contains_eq_mem,
          decide_eq_true_eq, List.mem_toFinset]
        exact ⟨fun hx => hx.2, fun hx => ⟨hbound j hx, hx⟩⟩
      linarith
    have hV_eq : V totalPrimes * OddStoppingTree.localRejectedGap g totalPrimes limitIdx accIdx +
        (accIdx.map (fun j => g j * V j)).sum = 1 - V limitIdx := by linarith
    calc
      h 1 - h 1 * ((accIdx.map (fun j => g j * V j)).sum -
          V totalPrimes * OddStoppingTree.gapAccepted g totalPrimes accepted)
          = h 1 * ((1 - (accIdx.map (fun j => g j * V j)).sum) +
              V totalPrimes * OddStoppingTree.gapAccepted g totalPrimes accepted) := by ring
      _ = h 1 * (V limitIdx + V totalPrimes *
            (OddStoppingTree.localRejectedGap g totalPrimes limitIdx accIdx +
              OddStoppingTree.gapAccepted g totalPrimes accepted)) := by
            congr 1; linarith

private theorem treeDivisorSumAccepted_mult_aux (ps : ℕ → ℕ) (g : ℕ → ℝ) (totalPrimes : ℕ)
    (hp : ∀ i < totalPrimes, (ps i).Prime)
    (hinj : ∀ i < totalPrimes, ∀ j < totalPrimes, i ≠ j → ps i ≠ ps j)
    (hg : ∀ i < totalPrimes, 0 ≤ g i ∧ g i < 1) :
    ∀ (acc : List (ℕ × List OddStoppingTree)) (limitIdx : ℕ) (h : ℕ → ℝ),
      limitIdx ≤ totalPrimes → OddStoppingTree.checkAccepted limitIdx acc = true →
      (∀ i < limitIdx, ∀ d : ℕ, d ∣ (∏ k ∈ Finset.range i, ps k) → h (ps i * d) = g i * h d) →
      treeDivisorSumAccepted ps h acc =
        h 1 * (((acc.map Prod.fst).map (fun j => g j * (∏ k ∈ Finset.range j, (1 - g k)))).sum -
          (∏ k ∈ Finset.range totalPrimes, (1 - g k)) *
            OddStoppingTree.gapAccepted g totalPrimes acc)
  | [], _, _, _, _, _ => by simp [treeDivisorSumAccepted, OddStoppingTree.gapAccepted]
  | (j, subs) :: rest, limitIdx, h, hle, hacc, hmult => by
    simp only [OddStoppingTree.checkAccepted, Bool.and_eq_true, decide_eq_true_eq] at hacc
    obtain ⟨⟨⟨hjlt, hlen⟩, hsubs⟩, hrest⟩ := hacc
    have hpsj : h (ps j) = g j * h 1 := by
      simpa using hmult j hjlt 1 (one_dvd _)
    have hscale : treeDivisorSumSubs ps (fun d => h (ps j * d)) 0 subs =
        g j * treeDivisorSumSubs ps h 0 subs := by
      rw [← treeDivisorSumSubs_const_mul]
      exact treeDivisorSumSubs_congr ps subs 0 j (fun d => h (ps j * d)) (fun d => g j * h d)
        (by lia) hsubs (fun d hd => hmult j hjlt d hd)
    have hsubs_eq := treeDivisorSumSubs_mult_aux ps g totalPrimes hp hinj hg subs 0 j h
      (le_trans hjlt.le hle) (by lia) hsubs (fun i hi => hmult i (lt_trans hi hjlt))
    have htele : ∑ k ∈ Finset.Ico 0 (0 + subs.length), g k * (∏ i ∈ Finset.range k, (1 - g i)) =
        1 - ∏ i ∈ Finset.range j, (1 - g i) := by
      rw [zero_add, hlen]
      have hIco : Finset.Ico 0 j = Finset.range j := by ext x; simp
      rw [hIco]
      exact prod_sub_telescope g j
    rw [htele] at hsubs_eq
    have hrest_eq := treeDivisorSumAccepted_mult_aux ps g totalPrimes hp hinj hg rest limitIdx h
      hle hrest hmult
    simp only [treeDivisorSumAccepted, OddStoppingTree.gapAccepted, List.map_cons, List.sum_cons]
    rw [hpsj, hscale, hsubs_eq, hrest_eq]
    ring

private theorem treeDivisorSumSubs_mult_aux (ps : ℕ → ℕ) (g : ℕ → ℝ) (totalPrimes : ℕ)
    (hp : ∀ i < totalPrimes, (ps i).Prime)
    (hinj : ∀ i < totalPrimes, ∀ j < totalPrimes, i ≠ j → ps i ≠ ps j)
    (hg : ∀ i < totalPrimes, 0 ≤ g i ∧ g i < 1) :
    ∀ (subs : List OddStoppingTree) (k bound : ℕ) (h : ℕ → ℝ),
      bound ≤ totalPrimes → k + subs.length ≤ bound → OddStoppingTree.checkSubs k subs = true →
      (∀ i < bound, ∀ d : ℕ, d ∣ (∏ r ∈ Finset.range i, ps r) → h (ps i * d) = g i * h d) →
      treeDivisorSumSubs ps h k subs =
        h 1 * ((∑ r ∈ Finset.Ico k (k + subs.length), g r * (∏ i ∈ Finset.range r, (1 - g i))) +
          (∏ i ∈ Finset.range totalPrimes, (1 - g i)) *
            OddStoppingTree.gapSubs g totalPrimes k subs)
  | [], k, _, _, _, _, _, _ => by simp [treeDivisorSumSubs, OddStoppingTree.gapSubs]
  | sub :: rest, k, bound, h, hbm, hle, hsubs, hmult => by
    simp only [List.length_cons] at hle
    simp only [OddStoppingTree.checkSubs, Bool.and_eq_true] at hsubs
    have hkb : k < bound := by lia
    have hscale : treeDivisorSum ps (fun d => h (ps k * d)) sub = g k * treeDivisorSum ps h sub := by
      rw [← treeDivisorSum_const_mul]
      exact treeDivisorSum_congr ps sub k (fun d => h (ps k * d)) (fun d => g k * h d)
        hsubs.1 (fun d hd => hmult k hkb d hd)
    have hsub_eq := treeDivisorSum_mult_aux ps g totalPrimes hp hinj hg sub k h
      (le_trans hkb.le hbm) hsubs.1 (fun i hi => hmult i (lt_trans hi hkb))
    have hrest_eq := treeDivisorSumSubs_mult_aux ps g totalPrimes hp hinj hg rest (k + 1) bound h
      hbm (by lia) hsubs.2 hmult
    have hIco_split :
        (∑ r ∈ Finset.Ico k (k + (rest.length + 1)), g r * (∏ i ∈ Finset.range r, (1 - g i))) =
          g k * (∏ i ∈ Finset.range k, (1 - g i)) +
          ∑ r ∈ Finset.Ico (k + 1) ((k + 1) + rest.length), g r * (∏ i ∈ Finset.range r, (1 - g i)) := by
      have hset : Finset.Ico k (k + (rest.length + 1)) =
          insert k (Finset.Ico (k + 1) ((k + 1) + rest.length)) := by
        ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; lia
      rw [hset, Finset.sum_insert (by simp)]
    simp only [treeDivisorSumSubs, OddStoppingTree.gapSubs, List.length_cons]
    rw [hscale, hsub_eq, hrest_eq, hIco_split]
    ring
end

/-- **Pruned Stopping-Tree Upper Sieve Identity & Rigor Fix #1 (`pruned_tree_sieve_bound`)**:
    Simultaneously invokes ALL THREE Master Identity theorems of `OddStoppingTree.lean`:
    1. `OddStoppingTree.indicator_le_evalTree` (pointwise upper sieve dominance);
    2. `OddStoppingTree.abs_evalTree_le_treeExactMaxWeight` (**Rigor Fix #1**: `|w_T(n)| ≤ wCap`);
    3. `OddStoppingTree.normalizedTreeGap_mono` (deleting primes `p ∣ N` contracts the gap). -/
theorem pruned_tree_sieve_bound (mode : WeightMode) {N m wCap : ℕ} (heven : Even N) {Z : ℝ}
    (T : OddStoppingTree) (hwf : OddStoppingTree.WellFormed m T)
    (hwcap : OddStoppingTree.treeExactMaxWeight m T ≤ wCap)
    (ps : ℕ → ℕ)
    (hp : ∀ i < m, (ps i).Prime ∧ 3 ≤ ps i)
    (hinj : ∀ i < m, ∀ j < m, i ≠ j → ps i ≠ ps j)
    (hcover : ∀ r : ℕ, r.Prime → ¬ r ∣ N → ((r : ℝ) ≤ Z ↔ ∃ i < m, ps i = r))
    {q₀ : ℕ} (hq₀_cop : ∀ i < m, Nat.Coprime (ps i) q₀) :
    let gAll : ℕ → ℝ := fun i => 1 / ((ps i : ℝ) - 1)
    (∀ S : Finset ℕ, |OddStoppingTree.evalTree S T| ≤ (wCap : ℤ)) ∧
    sievedVonMangoldtDvd mode N Z q₀ ≤
      (modeVolumeX mode (N : ℝ) / (Nat.totient q₀ : ℝ)) * sieveVolume N Z *
        (1 + OddStoppingTree.normalizedTreeGap gAll m m T) +
      |treeDivisorSum ps (fun d => if Nat.Coprime d N then progressionRem mode N (q₀ * d) else 0) T| := by
  intro gAll
  refine ⟨fun S => (OddStoppingTree.abs_evalTree_le_treeExactMaxWeight m T hwf S).trans
      (by exact_mod_cast hwcap), ?_⟩
  have hVN_pos : 0 < sieveVolume N Z := sieveVolume_pos_of_even heven Z
  -- Step 1: Pointwise upper sieve via `OddStoppingTree.indicator_le_evalTree`
  have hpoint :
      sievedVonMangoldtDvd mode N Z q₀ ≤
        ∑ n ∈ (Finset.range N).filter (fun n => q₀ ∣ N - n),
          vonMangoldtWeight mode N n *
            (OddStoppingTree.evalTree
              ((Finset.range m).filter (fun i => ¬ ps i ∣ N ∧ ps i ∣ N - n)) T : ℝ) := by
    unfold sievedVonMangoldtDvd
    have hsplit_f :
        (Finset.range N).filter (fun n => q₀ ∣ N - n ∧ ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n) =
        ((Finset.range N).filter (fun n => q₀ ∣ N - n)).filter
          (fun n => ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n) := by
      ext n; simp only [Finset.mem_filter]; tauto
    rw [hsplit_f, Finset.sum_filter]
    refine Finset.sum_le_sum fun n hn => ?_
    have hnN : n ≤ N := (Finset.mem_range.mp (Finset.mem_filter.mp hn).1).le
    have hw_nn : 0 ≤ vonMangoldtWeight mode N n := vonMangoldtWeight_nonneg mode hnN
    set Sn := (Finset.range m).filter (fun i => ¬ ps i ∣ N ∧ ps i ∣ N - n)
    have hind := OddStoppingTree.indicator_le_evalTree m T hwf Sn
    have heq_iff : (Sn ∩ Finset.range m = ∅) ↔
        ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n := by
      constructor
      · intro hempty r hr hrN hrZ hrdvd
        rcases (hcover r hr hrN).mp hrZ with ⟨i, him, rfl⟩
        have hmem : i ∈ Sn ∩ Finset.range m :=
          Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr him, hrN, hrdvd⟩,
            Finset.mem_range.mpr him⟩
        rw [hempty] at hmem
        exact Finset.notMem_empty i hmem
      · intro h
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i hi
        have hiS := (Finset.mem_inter.mp hi).1
        simp only [Sn, Finset.mem_filter, Finset.mem_range] at hiS
        have hpi := (hp i hiS.1).1
        have hpZ : (ps i : ℝ) ≤ Z := (hcover (ps i) hpi hiS.2.1).mpr ⟨i, hiS.1, rfl⟩
        exact h (ps i) hpi hiS.2.1 hpZ hiS.2.2
    have hindR : (if ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n then (1 : ℝ) else 0) ≤
        (OddStoppingTree.evalTree Sn T : ℝ) := by
      rw [← heq_iff]
      by_cases hE : Sn ∩ Finset.range m = ∅
      · simp only [hE, ↓reduceIte] at hind ⊢; exact_mod_cast hind
      · simp only [hE, ↓reduceIte] at hind ⊢; exact_mod_cast hind
    calc
      (if ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n then vonMangoldtWeight mode N n else 0)
          = vonMangoldtWeight mode N n *
              (if ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n then (1 : ℝ) else 0) := by
            split_ifs <;> ring
      _ ≤ vonMangoldtWeight mode N n * (OddStoppingTree.evalTree Sn T : ℝ) :=
            mul_le_mul_of_nonneg_left hindR hw_nn
  -- Step 2: Expand via `treeDivisorSum_eval_aux`
  have hexpand :
      (∑ n ∈ (Finset.range N).filter (fun n => q₀ ∣ N - n),
        vonMangoldtWeight mode N n *
          (OddStoppingTree.evalTree
            ((Finset.range m).filter (fun i => ¬ ps i ∣ N ∧ ps i ∣ N - n)) T : ℝ)) =
      treeDivisorSum ps (fun d => if Nat.Coprime d N then progressionSum mode N (q₀ * d) else 0) T := by
    have h1 : ∀ n ∈ (Finset.range N).filter (fun n => q₀ ∣ N - n),
        vonMangoldtWeight mode N n *
          (OddStoppingTree.evalTree
            ((Finset.range m).filter (fun i => ¬ ps i ∣ N ∧ ps i ∣ N - n)) T : ℝ) =
        treeDivisorSum ps (fun d => if Nat.Coprime d N ∧ q₀ * d ∣ N - n then vonMangoldtWeight mode N n else 0) T := by
      intro n hn
      have hq₀_dvd : q₀ ∣ N - n := (Finset.mem_filter.mp hn).2
      set Sn := (Finset.range m).filter (fun i => ¬ ps i ∣ N ∧ ps i ∣ N - n)
      have heval := treeDivisorSum_eval_aux ps N (N - n) Sn m (fun i hi => (hp i hi).1) hinj
        (fun i hi => by simp [Sn, hi]) T m q₀ le_rfl hwf hq₀_dvd hq₀_cop
      rw [← heval, ← treeDivisorSum_const_mul]
      refine treeDivisorSum_congr ps T m _ _ hwf (fun d _ => ?_)
      split_ifs <;> ring
    rw [Finset.sum_congr rfl h1, ← treeDivisorSum_finset_sum]
    refine treeDivisorSum_congr ps T m _ _ hwf (fun d _ => ?_)
    by_cases hcN : Nat.Coprime d N
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hcN)]
      simp only [eq_true hcN, true_and]
      unfold progressionSum
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases h1 : q₀ * d ∣ N - n
      · have h2 : q₀ ∣ N - n := dvd_trans (dvd_mul_right q₀ d) h1
        simp [h1, h2]
      · simp [h1]
    · simp only [hcN, false_and, ite_false]
      exact Finset.sum_const_zero
  -- Step 3: Split into main term + remainder
  have hsplit_rem :
      treeDivisorSum ps (fun d => if Nat.Coprime d N then progressionSum mode N (q₀ * d) else 0) T =
        modeVolumeX mode (N : ℝ) *
          treeDivisorSum ps (fun d => if Nat.Coprime d N then 1 / (Nat.totient (q₀ * d) : ℝ) else 0) T +
        treeDivisorSum ps (fun d => if Nat.Coprime d N then progressionRem mode N (q₀ * d) else 0) T := by
    have hfun : (fun d => if Nat.Coprime d N then progressionSum mode N (q₀ * d) else 0) =
        fun d => modeVolumeX mode (N : ℝ) *
            (if Nat.Coprime d N then 1 / (Nat.totient (q₀ * d) : ℝ) else 0) +
          (if Nat.Coprime d N then progressionRem mode N (q₀ * d) else 0) := by
      ext d; unfold progressionRem; split_ifs <;> ring
    rw [hfun, treeDivisorSum_add, treeDivisorSum_const_mul]
  -- Step 4: Evaluate main term via `treeDivisorSum_mult_aux` with `gN i = if ps i ∣ N then 0 else gAll i`
  let gN : ℕ → ℝ := fun i => if ps i ∣ N then 0 else gAll i
  have hgN : ∀ i < m, 0 ≤ gN i ∧ gN i ≤ gAll i ∧ gAll i < 1 := fun i hi => by
    have h3 : (3 : ℝ) ≤ (ps i : ℝ) := by exact_mod_cast (hp i hi).2
    have hgAll_nn : 0 ≤ gAll i := div_nonneg zero_le_one (by linarith)
    have hgAll_lt : gAll i < 1 := by dsimp [gAll]; rw [div_lt_one (by linarith)]; linarith
    dsimp [gN]; split_ifs
    · exact ⟨le_rfl, hgAll_nn, hgAll_lt⟩
    · exact ⟨hgAll_nn, le_rfl, hgAll_lt⟩
  have hmult : ∀ i < m, ∀ d : ℕ, d ∣ (∏ k ∈ Finset.range i, ps k) →
      (if Nat.Coprime (ps i * d) N then (1 : ℝ) / (Nat.totient (q₀ * (ps i * d)) : ℝ) else 0) =
        gN i * (if Nat.Coprime d N then (1 : ℝ) / (Nat.totient (q₀ * d) : ℝ) else 0) := by
    intro i hi d hd
    have hpi : (ps i).Prime := (hp i hi).1
    have hcop_prod : Nat.Coprime (ps i) (∏ k ∈ Finset.range i, ps k) := by
      refine Nat.Coprime.prod_right fun k hk => ?_
      have hkm : k < m := lt_trans (Finset.mem_range.mp hk) hi
      have hne := hinj i hi k hkm (Nat.ne_of_gt (Finset.mem_range.mp hk))
      exact hpi.coprime_iff_not_dvd.mpr fun hdv =>
        hne ((Nat.prime_dvd_prime_iff_eq hpi (hp k hkm).1).mp hdv)
    have hcop_d : Nat.Coprime (ps i) d := Nat.Coprime.coprime_dvd_right hd hcop_prod
    have hcop_q0d : Nat.Coprime (ps i) (q₀ * d) := (hq₀_cop i hi).mul_right hcop_d
    by_cases hdivN : ps i ∣ N
    · have hnotc : ¬ Nat.Coprime (ps i * d) N := fun hc =>
        (hpi.coprime_iff_not_dvd.mp (Nat.coprime_mul_iff_left.mp hc).1) hdivN
      simp [gN, hdivN, hnotc]
    · have hcpi : Nat.Coprime (ps i) N := hpi.coprime_iff_not_dvd.mpr hdivN
      have hciff : Nat.Coprime (ps i * d) N ↔ Nat.Coprime d N :=
        ⟨fun hc => (Nat.coprime_mul_iff_left.mp hc).2, fun hc => hcpi.mul_left hc⟩
      simp only [gN, hdivN, ↓reduceIte, hciff]
      split_ifs with hcdN
      · rw [show q₀ * (ps i * d) = ps i * (q₀ * d) by ring,
          Nat.totient_mul hcop_q0d, Nat.totient_prime hpi]
        have h1 : 1 ≤ ps i := hpi.one_le
        rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_one, one_div_mul_one_div]
      · ring
  have hmain := treeDivisorSum_mult_aux ps gN m (fun i hi => (hp i hi).1) hinj
    (fun i hi => ⟨(hgN i hi).1, lt_of_le_of_lt (hgN i hi).2.1 (hgN i hi).2.2⟩)
    T m (fun d => if Nat.Coprime d N then 1 / (Nat.totient (q₀ * d) : ℝ) else 0)
    le_rfl hwf hmult
  rw [ite_eq_left_of_eq_true _ _ (eq_true (Nat.coprime_one_left N)), mul_one] at hmain
  -- Step 5: Match `∏ k ∈ range m, (1 - gN k) = sieveVolume N Z`
  have hprod_eq : (∏ k ∈ Finset.range m, (1 - gN k)) = sieveVolume N Z := by
    have hsplit_gN : (∏ k ∈ Finset.range m, (1 - gN k)) =
        ∏ k ∈ (Finset.range m).filter (fun i => ¬ ps i ∣ N), (1 - gAll k) := by
      rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range m) (fun i => ¬ ps i ∣ N)]
      have h1 : (∏ k ∈ (Finset.range m).filter (fun i => ¬ ps i ∣ N), (1 - gN k)) =
          ∏ k ∈ (Finset.range m).filter (fun i => ¬ ps i ∣ N), (1 - gAll k) :=
        Finset.prod_congr rfl fun k hk => by simp [gN, (Finset.mem_filter.mp hk).2]
      have h2 : (∏ k ∈ (Finset.range m).filter (fun i => ¬ ¬ ps i ∣ N), (1 - gN k)) = 1 :=
        Finset.prod_eq_one fun k hk => by
          have hd : ps k ∣ N := not_not.mp (Finset.mem_filter.mp hk).2
          simp [gN, hd]
      rw [h1, h2, mul_one]
    rw [hsplit_gN]
    unfold sieveVolume
    refine Finset.prod_nbij ps ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
      have hpk := (hp k hk.1).1
      have hpZ : (ps k : ℝ) ≤ Z := (hcover (ps k) hpk hk.2).mpr ⟨k, hk.1, rfl⟩
      have hfl := (Nat.le_floor_iff (le_trans (Nat.cast_nonneg _) hpZ)).mpr hpZ
      exact ⟨by lia, hpk, hk.2⟩
    · intro i hi j hj heq
      by_contra hne
      exact hinj i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
        j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) hne heq
    · intro p hp_mem
      have hp_f := Finset.mem_filter.mp (Finset.mem_coe.mp hp_mem)
      have hpZ : (p : ℝ) ≤ Z := by
        have hZ_nn : 0 ≤ Z := by
          by_contra hneg
          have hfl0 : Nat.floor Z = 0 := Nat.floor_of_nonpos (le_of_not_ge hneg)
          have hlt := Finset.mem_range.mp hp_f.1
          have := hp_f.2.1.pos; lia
        have hlt := Finset.mem_range.mp hp_f.1
        exact (Nat.le_floor_iff hZ_nn).mp (by lia)
      rcases (hcover p hp_f.2.1 hp_f.2.2).mp hpZ with ⟨i, him, rfl⟩
      exact ⟨i, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr him, hp_f.2.2⟩), rfl⟩
    · intro k _; rfl
  -- Step 6: Apply `OddStoppingTree.normalizedTreeGap_mono`!
  have hgap_mono := (OddStoppingTree.normalizedTreeGap_mono hgN T m le_rfl hwf).2
  have hcoeff_nn : 0 ≤ (modeVolumeX mode (N : ℝ) / (Nat.totient q₀ : ℝ)) * sieveVolume N Z :=
    mul_nonneg (div_nonneg (div_nonneg (Nat.cast_nonneg N) (modeNormConst_pos mode).le)
      (Nat.cast_nonneg _)) hVN_pos.le
  have hmain_le :
      modeVolumeX mode (N : ℝ) *
          treeDivisorSum ps (fun d => if Nat.Coprime d N then 1 / (Nat.totient (q₀ * d) : ℝ) else 0) T ≤
        (modeVolumeX mode (N : ℝ) / (Nat.totient q₀ : ℝ)) * sieveVolume N Z *
          (1 + OddStoppingTree.normalizedTreeGap gAll m m T) := by
    rw [hmain, hprod_eq]
    have hmul := mul_le_mul_of_nonneg_left (by linarith :
      1 + OddStoppingTree.normalizedTreeGap gN m m T ≤
        1 + OddStoppingTree.normalizedTreeGap gAll m m T) hcoeff_nn
    have hrew : modeVolumeX mode (N : ℝ) *
        (1 / (Nat.totient q₀ : ℝ) *
          (sieveVolume N Z + sieveVolume N Z * OddStoppingTree.normalizedTreeGap gN m m T)) =
        (modeVolumeX mode (N : ℝ) / (Nat.totient q₀ : ℝ)) * sieveVolume N Z *
          (1 + OddStoppingTree.normalizedTreeGap gN m m T) := by ring
    linarith
  have hrem_abs :
      treeDivisorSum ps (fun d => if Nat.Coprime d N then progressionRem mode N (q₀ * d) else 0) T ≤
        |treeDivisorSum ps (fun d => if Nat.Coprime d N then progressionRem mode N (q₀ * d) else 0) T| :=
    le_abs_self _
  rw [hexpand, hsplit_rem] at hpoint
  linarith

/-- **Coprime-Restricted Pruned Stopping-Tree Upper Sieve Bound (`pruned_tree_sieve_bound_coprime`)**:
    splits off `{n < N : ¬ (n, K) = 1}` BEFORE applying `OddStoppingTree.indicator_le_evalTree`
    (so indicator ∈ {0, 1}, costing at most `modeWeightMax * log N * ω(K)`), and leaves the pure
    coprime remainder `treeDivisorSum ... (progressionRemCoprime mode N K (q₀ * d)) T`. -/
theorem pruned_tree_sieve_bound_coprime (mode : WeightMode) {N m wCap : ℕ} (heven : Even N)
    (hN : 1 ≤ N) {Z : ℝ}
    (T : OddStoppingTree) (hwf : OddStoppingTree.WellFormed m T)
    (hwcap : OddStoppingTree.treeExactMaxWeight m T ≤ wCap)
    (ps : ℕ → ℕ)
    (hp : ∀ i < m, (ps i).Prime ∧ 3 ≤ ps i)
    (hinj : ∀ i < m, ∀ j < m, i ≠ j → ps i ≠ ps j)
    (hcover : ∀ r : ℕ, r.Prime → ¬ r ∣ N → ((r : ℝ) ≤ Z ↔ ∃ i < m, ps i = r))
    {q₀ : ℕ} (hq₀_cop : ∀ i < m, Nat.Coprime (ps i) q₀)
    {K : ℕ} (hK : K ≠ 0) :
    let gAll : ℕ → ℝ := fun i => 1 / ((ps i : ℝ) - 1)
    sievedVonMangoldtDvd mode N Z q₀ ≤
      modeWeightMax mode * Real.log (N : ℝ) * (K.primeFactors.card : ℝ) +
      (modeVolumeX mode (N : ℝ) / (Nat.totient q₀ : ℝ)) * sieveVolume N Z *
        (1 + OddStoppingTree.normalizedTreeGap gAll m m T) +
      |treeDivisorSum ps (fun d => if Nat.Coprime d N then progressionRemCoprime mode N K (q₀ * d) else 0) T| := by
  intro gAll
  have _ := hwcap
  have hVN_pos : 0 < sieveVolume N Z := sieveVolume_pos_of_even heven Z
  have hsplit_K :
      sievedVonMangoldtDvd mode N Z q₀ ≤
        (∑ n ∈ ((Finset.range N).filter (fun n => Nat.Coprime n K ∧ q₀ ∣ N - n)).filter
          (fun n => ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n),
          vonMangoldtWeight mode N n) +
        modeWeightMax mode * Real.log (N : ℝ) * (K.primeFactors.card : ℝ) := by
    unfold sievedVonMangoldtDvd
    set A := (Finset.range N).filter
      (fun n => q₀ ∣ N - n ∧ ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n)
    have hpart := (Finset.sum_filter_add_sum_filter_not A (fun n => Nat.Coprime n K)
      (fun n => vonMangoldtWeight mode N n)).symm
    have hcop_eq : A.filter (fun n => Nat.Coprime n K) =
        ((Finset.range N).filter (fun n => Nat.Coprime n K ∧ q₀ ∣ N - n)).filter
          (fun n => ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n) := by
      ext n; simp only [A, Finset.mem_filter]; tauto
    have hnot_le : (∑ n ∈ A.filter (fun n => ¬ Nat.Coprime n K), vonMangoldtWeight mode N n) ≤
        ∑ n ∈ (Finset.range N).filter (fun n => ¬ Nat.Coprime n K), vonMangoldtWeight mode N n := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro n hn; simp only [A, Finset.mem_filter] at hn ⊢; exact ⟨hn.1.1, hn.2⟩
      · intro n hn _; exact vonMangoldtWeight_nonneg mode (Finset.mem_range.mp (Finset.mem_filter.mp hn).1).le
    rw [hpart, hcop_eq]
    exact add_le_add le_rfl (hnot_le.trans (sum_vonMangoldtWeight_not_coprime_le mode hN hK))
  have hpoint :
      (∑ n ∈ ((Finset.range N).filter (fun n => Nat.Coprime n K ∧ q₀ ∣ N - n)).filter
        (fun n => ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n),
        vonMangoldtWeight mode N n) ≤
      ∑ n ∈ (Finset.range N).filter (fun n => Nat.Coprime n K ∧ q₀ ∣ N - n),
        vonMangoldtWeight mode N n *
          (OddStoppingTree.evalTree
            ((Finset.range m).filter (fun i => ¬ ps i ∣ N ∧ ps i ∣ N - n)) T : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun n hn => ?_
    have hnN : n ≤ N := (Finset.mem_range.mp (Finset.mem_filter.mp hn).1).le
    have hw_nn : 0 ≤ vonMangoldtWeight mode N n := vonMangoldtWeight_nonneg mode hnN
    set Sn := (Finset.range m).filter (fun i => ¬ ps i ∣ N ∧ ps i ∣ N - n)
    have hind := OddStoppingTree.indicator_le_evalTree m T hwf Sn
    have heq_iff : (Sn ∩ Finset.range m = ∅) ↔
        ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n := by
      constructor
      · intro hempty r hr hrN hrZ hrdvd
        rcases (hcover r hr hrN).mp hrZ with ⟨i, him, rfl⟩
        have hmem : i ∈ Sn ∩ Finset.range m :=
          Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr him, hrN, hrdvd⟩,
            Finset.mem_range.mpr him⟩
        rw [hempty] at hmem; exact Finset.notMem_empty i hmem
      · intro h
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i hi
        have hiS := (Finset.mem_inter.mp hi).1
        simp only [Sn, Finset.mem_filter, Finset.mem_range] at hiS
        have hpi := (hp i hiS.1).1
        have hpZ : (ps i : ℝ) ≤ Z := (hcover (ps i) hpi hiS.2.1).mpr ⟨i, hiS.1, rfl⟩
        exact h (ps i) hpi hiS.2.1 hpZ hiS.2.2
    have hindR : (if ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n then (1 : ℝ) else 0) ≤
        (OddStoppingTree.evalTree Sn T : ℝ) := by
      rw [← heq_iff]; split_ifs at hind ⊢ <;> exact_mod_cast hind
    calc (if ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n then vonMangoldtWeight mode N n else 0)
        = vonMangoldtWeight mode N n *
            (if ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n then (1 : ℝ) else 0) := by
          split_ifs <;> ring
      _ ≤ vonMangoldtWeight mode N n * (OddStoppingTree.evalTree Sn T : ℝ) :=
          mul_le_mul_of_nonneg_left hindR hw_nn
  have hexpand :
      (∑ n ∈ (Finset.range N).filter (fun n => Nat.Coprime n K ∧ q₀ ∣ N - n),
        vonMangoldtWeight mode N n *
          (OddStoppingTree.evalTree
            ((Finset.range m).filter (fun i => ¬ ps i ∣ N ∧ ps i ∣ N - n)) T : ℝ)) =
      treeDivisorSum ps (fun d => if Nat.Coprime d N then progressionSumCoprime mode N K (q₀ * d) else 0) T := by
    have h1 : ∀ n ∈ (Finset.range N).filter (fun n => Nat.Coprime n K ∧ q₀ ∣ N - n),
        vonMangoldtWeight mode N n *
          (OddStoppingTree.evalTree
            ((Finset.range m).filter (fun i => ¬ ps i ∣ N ∧ ps i ∣ N - n)) T : ℝ) =
        treeDivisorSum ps (fun d => if Nat.Coprime d N ∧ q₀ * d ∣ N - n then vonMangoldtWeight mode N n else 0) T := by
      intro n hn
      have hq₀_dvd : q₀ ∣ N - n := (Finset.mem_filter.mp hn).2.2
      set Sn := (Finset.range m).filter (fun i => ¬ ps i ∣ N ∧ ps i ∣ N - n)
      have heval := treeDivisorSum_eval_aux ps N (N - n) Sn m (fun i hi => (hp i hi).1) hinj
        (fun i hi => by simp [Sn, hi]) T m q₀ le_rfl hwf hq₀_dvd hq₀_cop
      rw [← heval, ← treeDivisorSum_const_mul]
      refine treeDivisorSum_congr ps T m _ _ hwf (fun d _ => ?_)
      split_ifs <;> ring
    rw [Finset.sum_congr rfl h1, ← treeDivisorSum_finset_sum]
    refine treeDivisorSum_congr ps T m _ _ hwf (fun d _ => ?_)
    by_cases hcN : Nat.Coprime d N
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hcN)]
      simp only [eq_true hcN, true_and]
      unfold progressionSumCoprime
      rw [← Finset.sum_filter]
      congr 1; ext n; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hnr, hnc, _⟩, hqd⟩; exact ⟨hnr, hnc, hqd⟩
      · rintro ⟨hnr, hnc, hqd⟩; exact ⟨⟨hnr, hnc, dvd_trans (dvd_mul_right q₀ d) hqd⟩, hqd⟩
    · simp only [hcN, false_and, ite_false]; exact Finset.sum_const_zero
  have hsplit_rem :
      treeDivisorSum ps (fun d => if Nat.Coprime d N then progressionSumCoprime mode N K (q₀ * d) else 0) T =
        modeVolumeX mode (N : ℝ) *
          treeDivisorSum ps (fun d => if Nat.Coprime d N then 1 / (Nat.totient (q₀ * d) : ℝ) else 0) T +
        treeDivisorSum ps (fun d => if Nat.Coprime d N then progressionRemCoprime mode N K (q₀ * d) else 0) T := by
    have hfun : (fun d => if Nat.Coprime d N then progressionSumCoprime mode N K (q₀ * d) else 0) =
        fun d => modeVolumeX mode (N : ℝ) *
            (if Nat.Coprime d N then 1 / (Nat.totient (q₀ * d) : ℝ) else 0) +
          (if Nat.Coprime d N then progressionRemCoprime mode N K (q₀ * d) else 0) := by
      ext d; unfold progressionRemCoprime; split_ifs <;> ring
    rw [hfun, treeDivisorSum_add, treeDivisorSum_const_mul]
  let gN : ℕ → ℝ := fun i => if ps i ∣ N then 0 else gAll i
  have hgN : ∀ i < m, 0 ≤ gN i ∧ gN i ≤ gAll i ∧ gAll i < 1 := fun i hi => by
    have h3 : (3 : ℝ) ≤ (ps i : ℝ) := by exact_mod_cast (hp i hi).2
    have hgAll_nn : 0 ≤ gAll i := div_nonneg zero_le_one (by linarith)
    have hgAll_lt : gAll i < 1 := by dsimp [gAll]; rw [div_lt_one (by linarith)]; linarith
    dsimp [gN]; split_ifs
    · exact ⟨le_rfl, hgAll_nn, hgAll_lt⟩
    · exact ⟨hgAll_nn, le_rfl, hgAll_lt⟩
  have hmult : ∀ i < m, ∀ d : ℕ, d ∣ (∏ k ∈ Finset.range i, ps k) →
      (if Nat.Coprime (ps i * d) N then (1 : ℝ) / (Nat.totient (q₀ * (ps i * d)) : ℝ) else 0) =
        gN i * (if Nat.Coprime d N then (1 : ℝ) / (Nat.totient (q₀ * d) : ℝ) else 0) := by
    intro i hi d hd
    have hpi : (ps i).Prime := (hp i hi).1
    have hcop_prod : Nat.Coprime (ps i) (∏ k ∈ Finset.range i, ps k) := by
      refine Nat.Coprime.prod_right fun k hk => ?_
      have hkm : k < m := lt_trans (Finset.mem_range.mp hk) hi
      have hne := hinj i hi k hkm (Nat.ne_of_gt (Finset.mem_range.mp hk))
      exact hpi.coprime_iff_not_dvd.mpr fun hdv =>
        hne ((Nat.prime_dvd_prime_iff_eq hpi (hp k hkm).1).mp hdv)
    have hcop_d : Nat.Coprime (ps i) d := Nat.Coprime.coprime_dvd_right hd hcop_prod
    have hcop_q0d : Nat.Coprime (ps i) (q₀ * d) := (hq₀_cop i hi).mul_right hcop_d
    by_cases hdivN : ps i ∣ N
    · have hnotc : ¬ Nat.Coprime (ps i * d) N := fun hc =>
        (hpi.coprime_iff_not_dvd.mp (Nat.coprime_mul_iff_left.mp hc).1) hdivN
      simp [gN, hdivN, hnotc]
    · have hcpi : Nat.Coprime (ps i) N := hpi.coprime_iff_not_dvd.mpr hdivN
      have hciff : Nat.Coprime (ps i * d) N ↔ Nat.Coprime d N :=
        ⟨fun hc => (Nat.coprime_mul_iff_left.mp hc).2, fun hc => hcpi.mul_left hc⟩
      simp only [gN, hdivN, ↓reduceIte, hciff]
      split_ifs with hcdN
      · rw [show q₀ * (ps i * d) = ps i * (q₀ * d) by ring,
          Nat.totient_mul hcop_q0d, Nat.totient_prime hpi]
        have h1 : 1 ≤ ps i := hpi.one_le
        rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_one, one_div_mul_one_div]
      · ring
  have hmain := treeDivisorSum_mult_aux ps gN m (fun i hi => (hp i hi).1) hinj
    (fun i hi => ⟨(hgN i hi).1, lt_of_le_of_lt (hgN i hi).2.1 (hgN i hi).2.2⟩)
    T m (fun d => if Nat.Coprime d N then 1 / (Nat.totient (q₀ * d) : ℝ) else 0)
    le_rfl hwf hmult
  rw [ite_eq_left_of_eq_true _ _ (eq_true (Nat.coprime_one_left N)), mul_one] at hmain
  -- Step 5: Match `∏ k ∈ range m, (1 - gN k) = sieveVolume N Z`
  have hprod_eq : (∏ k ∈ Finset.range m, (1 - gN k)) = sieveVolume N Z := by
    have hsplit_gN : (∏ k ∈ Finset.range m, (1 - gN k)) =
        ∏ k ∈ (Finset.range m).filter (fun i => ¬ ps i ∣ N), (1 - gAll k) := by
      rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range m) (fun i => ¬ ps i ∣ N)]
      have h1 : (∏ k ∈ (Finset.range m).filter (fun i => ¬ ps i ∣ N), (1 - gN k)) =
          ∏ k ∈ (Finset.range m).filter (fun i => ¬ ps i ∣ N), (1 - gAll k) :=
        Finset.prod_congr rfl fun k hk => by simp [gN, (Finset.mem_filter.mp hk).2]
      have h2 : (∏ k ∈ (Finset.range m).filter (fun i => ¬ ¬ ps i ∣ N), (1 - gN k)) = 1 :=
        Finset.prod_eq_one fun k hk => by
          have hd : ps k ∣ N := not_not.mp (Finset.mem_filter.mp hk).2
          simp [gN, hd]
      rw [h1, h2, mul_one]
    rw [hsplit_gN]
    unfold sieveVolume
    refine Finset.prod_nbij ps ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
      have hpk := (hp k hk.1).1
      have hpZ : (ps k : ℝ) ≤ Z := (hcover (ps k) hpk hk.2).mpr ⟨k, hk.1, rfl⟩
      have hfl := (Nat.le_floor_iff (le_trans (Nat.cast_nonneg _) hpZ)).mpr hpZ
      exact ⟨by lia, hpk, hk.2⟩
    · intro i hi j hj heq
      by_contra hne
      exact hinj i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
        j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) hne heq
    · intro p hp_mem
      have hp_f := Finset.mem_filter.mp (Finset.mem_coe.mp hp_mem)
      have hpZ : (p : ℝ) ≤ Z := by
        have hZ_nn : 0 ≤ Z := by
          by_contra hneg
          have hfl0 : Nat.floor Z = 0 := Nat.floor_of_nonpos (le_of_not_ge hneg)
          have hlt := Finset.mem_range.mp hp_f.1
          have := hp_f.2.1.pos; lia
        have hlt := Finset.mem_range.mp hp_f.1
        exact (Nat.le_floor_iff hZ_nn).mp (by lia)
      rcases (hcover p hp_f.2.1 hp_f.2.2).mp hpZ with ⟨i, him, rfl⟩
      exact ⟨i, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr him, hp_f.2.2⟩), rfl⟩
    · intro k _; rfl
  -- Step 6: Apply `OddStoppingTree.normalizedTreeGap_mono`!
  have hgap_mono := (OddStoppingTree.normalizedTreeGap_mono hgN T m le_rfl hwf).2
  have hcoeff_nn : 0 ≤ (modeVolumeX mode (N : ℝ) / (Nat.totient q₀ : ℝ)) * sieveVolume N Z :=
    mul_nonneg (div_nonneg (div_nonneg (Nat.cast_nonneg N) (modeNormConst_pos mode).le)
      (Nat.cast_nonneg _)) hVN_pos.le
  have hmain_le :
      modeVolumeX mode (N : ℝ) *
          treeDivisorSum ps (fun d => if Nat.Coprime d N then 1 / (Nat.totient (q₀ * d) : ℝ) else 0) T ≤
        (modeVolumeX mode (N : ℝ) / (Nat.totient q₀ : ℝ)) * sieveVolume N Z *
          (1 + OddStoppingTree.normalizedTreeGap gAll m m T) := by
    rw [hmain, hprod_eq]
    have hmul := mul_le_mul_of_nonneg_left (by linarith :
      1 + OddStoppingTree.normalizedTreeGap gN m m T ≤
        1 + OddStoppingTree.normalizedTreeGap gAll m m T) hcoeff_nn
    have hrew : modeVolumeX mode (N : ℝ) *
        (1 / (Nat.totient q₀ : ℝ) *
          (sieveVolume N Z + sieveVolume N Z * OddStoppingTree.normalizedTreeGap gN m m T)) =
        (modeVolumeX mode (N : ℝ) / (Nat.totient q₀ : ℝ)) * sieveVolume N Z *
          (1 + OddStoppingTree.normalizedTreeGap gN m m T) := by ring
    linarith
  have hrem_abs :
      treeDivisorSum ps (fun d => if Nat.Coprime d N then progressionRemCoprime mode N K (q₀ * d) else 0) T ≤
        |treeDivisorSum ps (fun d => if Nat.Coprime d N then progressionRemCoprime mode N K (q₀ * d) else 0) T| :=
    le_abs_self _
  rw [hexpand, hsplit_rem] at hpoint
  linarith


/-! ### Part 4C: `FoldedHead` Iterated Deletion Contraction & Rigor Fix #2 -/

/-- **Iterated Prime-Deletion Contraction on ALL Conductors (`iterate_fullConductorSum_deletions`)**:
    Applies `FoldedHead.fullConductorSum_erase_le` inductively across any deleted subset `R ⊆ E`
    of primes dividing `N`. -/
theorem iterate_fullConductorSum_deletions (coeff weight : Finset ℕ → ℝ) (δ : ℕ → ℝ)
    (E R : Finset ℕ) (hR : R ⊆ E) (hδ : ∀ p ∈ E, 0 ≤ δ p ∧ δ p ≤ 1)
    (hw : ∀ u ⊆ E, 0 ≤ weight u)
    (hstep : ∀ p ∈ E, ∀ u ⊆ E.erase p, δ p * weight u ≤ weight (insert p u)) :
    (∏ p ∈ R, δ p) *
        fullConductorSum (upperConductorCoeff coeff (E \ R)) weight (E \ R) ≤
      fullConductorSum (upperConductorCoeff coeff E) weight E := by
  induction R using Finset.induction_on with
  | empty => simp
  | @insert p R hp ih =>
    have hR' : R ⊆ E := fun q hq => hR (Finset.mem_insert_of_mem hq)
    have hpE : p ∈ E := hR (Finset.mem_insert_self p R)
    have hpMem : p ∈ E \ R := Finset.mem_sdiff.mpr ⟨hpE, hp⟩
    have hset : E \ insert p R = (E \ R).erase p := by
      ext q; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
    have hsub : (E \ R).erase p ⊆ E.erase p := by
      intro q hq
      obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hq
      exact Finset.mem_erase.mpr ⟨hne, (Finset.mem_sdiff.mp hm).1⟩
    have herase := fullConductorSum_erase_le hpMem coeff weight (hδ p hpE).1 (hδ p hpE).2
      (fun u hu => hw u (hu.trans Finset.sdiff_subset))
      (fun u hu => hstep p hpE u (hu.trans hsub))
    have hprod_nonneg : 0 ≤ ∏ q ∈ R, δ q :=
      Finset.prod_nonneg fun q hq => (hδ q (hR' hq)).1
    rw [hset, Finset.prod_insert hp, mul_comm (δ p), mul_assoc]
    exact (mul_le_mul_of_nonneg_left herase hprod_nonneg).trans (ih hR')

/-- **Rigor Fix #2 (Ordinary Primitive `φ*` Deletion Contraction at `σ = 0`)**:
    Instantiates `iterate_fullConductorSum_deletions` for `weight(u) = (∏_{p ∈ u} (p - 2)) * factor u`
    (with any monotone nonnegative `factor`, e.g. `1` or degree moment `∑_{p ∈ u} deg p`)
    using `FoldedHead.phi_star_deletion_step`. -/
theorem folded_phi_star_deletion_contraction (coeff : Finset ℕ → ℝ) (factor : Finset ℕ → ℝ)
    (E R : Finset ℕ) (hR : R ⊆ E) (hE3 : ∀ p ∈ E, 3 ≤ p)
    (hf_nn : ∀ u ⊆ E, 0 ≤ factor u)
    (hf_mono : ∀ p ∈ E, ∀ u ⊆ E.erase p, factor u ≤ factor (insert p u)) :
    let δ : ℕ → ℝ := fun p => 1 - 1 / ((p : ℝ) - 1)
    let w : Finset ℕ → ℝ := fun u => (∏ q ∈ u, ((q : ℝ) - 2)) * factor u
    (∏ p ∈ R, δ p) * fullConductorSum (upperConductorCoeff coeff (E \ R)) w (E \ R) ≤
      fullConductorSum (upperConductorCoeff coeff E) w E := by
  intro δ w
  apply iterate_fullConductorSum_deletions coeff w δ E R hR
  · intro p hp
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hE3 p hp
    have hinv : 1 / ((p : ℝ) - 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hinv_nn : (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
    exact ⟨by dsimp [δ]; linarith, by dsimp [δ]; linarith⟩
  · intro u hu
    dsimp [w]
    refine mul_nonneg (Finset.prod_nonneg fun q hq => ?_) (hf_nn u hu)
    have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hE3 q (hu hq)
    linarith
  · intro p hp u hu
    have hp_not : p ∉ u := fun hmem => (Finset.mem_erase.mp (hu hmem)).1 rfl
    have hprod_nn : 0 ≤ ∏ q ∈ u, ((q : ℝ) - 2) :=
      Finset.prod_nonneg fun q hq => by
        have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hE3 q ((hu.trans (Finset.erase_subset p E)) hq)
        linarith
    have hstep_p : δ p ≤ (p : ℝ) - 2 := phi_star_deletion_step (hE3 p hp)
    have hp2_nn : 0 ≤ (p : ℝ) - 2 := by
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hE3 p hp
      linarith
    dsimp [w]
    rw [Finset.prod_insert hp_not]
    calc
      δ p * ((∏ q ∈ u, ((q : ℝ) - 2)) * factor u)
          ≤ ((p : ℝ) - 2) * ((∏ q ∈ u, ((q : ℝ) - 2)) * factor u) :=
            mul_le_mul_of_nonneg_right hstep_p (mul_nonneg hprod_nn (hf_nn u (hu.trans (Finset.erase_subset p E))))
      _ = (((p : ℝ) - 2) * ∏ q ∈ u, ((q : ℝ) - 2)) * factor u := by ring
      _ ≤ (((p : ℝ) - 2) * ∏ q ∈ u, ((q : ℝ) - 2)) * factor (insert p u) :=
            mul_le_mul_of_nonneg_left (hf_mono p hp u hu) (mul_nonneg hp2_nn hprod_nn)

/-- **Ordinary Non-Primitive `φ` Deletion Contraction**:
    Same contraction for `weight(u) = (∏_{p ∈ u} (p - 1)) * factor u`. -/
theorem folded_abs_deletion_contraction (coeff : Finset ℕ → ℝ) (factor : Finset ℕ → ℝ)
    (E R : Finset ℕ) (hR : R ⊆ E) (hE3 : ∀ p ∈ E, 3 ≤ p)
    (hf_nn : ∀ u ⊆ E, 0 ≤ factor u)
    (hf_mono : ∀ p ∈ E, ∀ u ⊆ E.erase p, factor u ≤ factor (insert p u)) :
    let δ : ℕ → ℝ := fun p => 1 - 1 / ((p : ℝ) - 1)
    let w : Finset ℕ → ℝ := fun u => (∏ q ∈ u, ((q : ℝ) - 1)) * factor u
    (∏ p ∈ R, δ p) * fullConductorSum (upperConductorCoeff coeff (E \ R)) w (E \ R) ≤
      fullConductorSum (upperConductorCoeff coeff E) w E := by
  intro δ w
  apply iterate_fullConductorSum_deletions coeff w δ E R hR
  · intro p hp
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hE3 p hp
    have hinv : 1 / ((p : ℝ) - 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hinv_nn : (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
    exact ⟨by dsimp [δ]; linarith, by dsimp [δ]; linarith⟩
  · intro u hu
    dsimp [w]
    refine mul_nonneg (Finset.prod_nonneg fun q hq => ?_) (hf_nn u hu)
    have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hE3 q (hu hq)
    linarith
  · intro p hp u hu
    have hp_not : p ∉ u := fun hmem => (Finset.mem_erase.mp (hu hmem)).1 rfl
    have hprod_nn : 0 ≤ ∏ q ∈ u, ((q : ℝ) - 1) :=
      Finset.prod_nonneg fun q hq => by
        have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hE3 q ((hu.trans (Finset.erase_subset p E)) hq)
        linarith
    have hstep_p : δ p ≤ (p : ℝ) - 1 := by
      have := phi_star_deletion_step (hE3 p hp); dsimp [δ]; linarith
    have hp1_nn : 0 ≤ (p : ℝ) - 1 := by
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hE3 p hp
      linarith
    dsimp [w]
    rw [Finset.prod_insert hp_not]
    calc
      δ p * ((∏ q ∈ u, ((q : ℝ) - 1)) * factor u)
          ≤ ((p : ℝ) - 1) * ((∏ q ∈ u, ((q : ℝ) - 1)) * factor u) :=
            mul_le_mul_of_nonneg_right hstep_p (mul_nonneg hprod_nn (hf_nn u (hu.trans (Finset.erase_subset p E))))
      _ = (((p : ℝ) - 1) * ∏ q ∈ u, ((q : ℝ) - 1)) * factor u := by ring
      _ ≤ (((p : ℝ) - 1) * ∏ q ∈ u, ((q : ℝ) - 1)) * factor (insert p u) :=
            mul_le_mul_of_nonneg_left (hf_mono p hp u hu) (mul_nonneg hp1_nn hprod_nn)

/-- **Exact `V_N(Z)` Denominator Cancellation for Folded Heads (`folded_conductor_div_VN_le`)**:
    Because `V_all(Z) ≤ V_N(Z) * ∏_{p ∈ R} (1 - 1 / (p - 1))` for the deleted primes `R ⊆ E`
    dividing `N`, the contraction factor `∏_{p ∈ R} δ(p)` cancels against `V_N(Z)`, certifying
    all `2^|E|` divisibility patterns of `N` from the single all-prime folded profile! -/
theorem folded_conductor_div_VN_le {S_N S_all δProd v VNz : ℝ}
    (hS_N : 0 ≤ S_N) (_hδ : 0 < δProd) (hv : 0 < v) (hVN : 0 < VNz)
    (hcontract : δProd * S_N ≤ S_all) (hvol : v ≤ VNz * δProd) :
    S_N / VNz ≤ S_all / v := by
  rw [div_le_div_iff₀ hVN hv]
  calc
    S_N * v ≤ S_N * (VNz * δProd) := mul_le_mul_of_nonneg_left hvol hS_N
    _ = (δProd * S_N) * VNz := by ring
    _ ≤ S_all * VNz := mul_le_mul_of_nonneg_right hcontract hVN.le

/-! ## Section 5: Clean Modular Interfaces (`PrimeGridHyp` & `ProgressionBoundHyp`) -/

/-- Number of bins covered by a packed RLE token list. -/
def tokenListLen : List ℕ → ℕ
  | [] => 0
  | tok :: rest => tok % 512 + tokenListLen rest

/-- Number of bins covered by a balanced `WitRunTree`. -/
def witRunTreeLen : WitRunTree → ℕ
  | .empty => 0
  | .leaf toks => tokenListLen toks
  | .branch l r => witRunTreeLen l + witRunTreeLen r

/-- `(j, rowIdx)` occurs during `evalRunLoop` of length `remLen` starting at `(j₀, rowIdx₀)` with `step`. -/
def InRunLoop (remLen j₀ rowIdx₀ step j rowIdx : ℕ) : Prop :=
  ∃ t < remLen, j = j₀ + t ∧ rowIdx = rowIdx₀ + t * step

/-- `(j, rowIdx)` occurs during `evalTokenList` starting at `j₀`. -/
def InTokenList : ℕ → List ℕ → ℕ → ℕ → Prop
  | _, [], _, _ => False
  | j₀, tok :: rest, j, rowIdx =>
    InRunLoop (tok % 512) j₀ (tok / 512 / 2) (tok / 512 % 2) j rowIdx ∨
    InTokenList (j₀ + tok % 512) rest j rowIdx

/-- `(j, rowIdx)` occurs during `checkWitRunTree` starting at `j₀`. -/
def InWitRunTree : ℕ → WitRunTree → ℕ → ℕ → Prop
  | _, .empty, _, _ => False
  | j₀, .leaf toks, j, rowIdx => InTokenList j₀ toks j rowIdx
  | j₀, .branch l r, j, rowIdx =>
    InWitRunTree j₀ l j rowIdx ∨ InWitRunTree (j₀ + witRunTreeLen l) r j rowIdx

/-- `(pPower, j, rowIdx)` actually occurs in cell `c`'s `firstWits` (`pPower = 1`) or `squareWits` (`pPower = 2`). -/
def CellUsesRow (c : FiniteCellCert) (pPower j rowIdx : ℕ) : Prop :=
  (pPower = 1 ∧ InWitRunTree (c.zBin + 1) c.firstWits j rowIdx) ∨
  (pPower = 2 ∧ InWitRunTree (c.zBin + 1) c.squareWits j rowIdx)

/-- Prime-grid and precomputed-table soundness hypothesis for a cell `c` at even `N`,
    matching `PrimeGridSoundness.lean` and `TreeCerts.lean`. -/
structure PrimeGridHyp (grids : SharedPrimeGrids) (grid : SharedPrimeGrid)
    (dpTab : DpRowTab) (c : FiniteCellCert) (N : ℕ) : Type where
  /-- Cost-nonincreasing list of all odd primes `≤ exp(zBin / stepInv)` with their logarithmic bin costs. -/
  allPrimes  : List (ℕ × ℕ)
  hSorted    : SortedCosts allPrimes
  hPrimes3   : ∀ q ∈ allPrimes, q.1.Prime ∧ 3 ≤ q.1
  hPrimesLe  : ∀ q ∈ allPrimes, (q.1 : ℝ) ≤ Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))
  hPrimeCost : ∀ q ∈ allPrimes, (q.1 : ℝ) ≤ Real.exp ((q.2 : ℝ) / (c.stepInv : ℝ))
  hNodup     : (allPrimes.map Prod.fst).Nodup
  hMaxCost   : maxPrimeCost allPrimes ≤ c.zBin
  hCover     : ∀ r : ℕ, r.Prime → ¬ r ∣ N →
    ((r : ℝ) ≤ Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ)) ↔ r ∈ allPrimes.map Prod.fst)
  /-- Cell volume lower bound `0 < volReal ≤ V_N(Z)` (e.g. `V_all(Z)`, avoiding 10-digit truncation loss). -/
  volReal : ℝ
  hVolPos : 0 < volReal
  hVolLo  : volReal ≤ sieveVolume N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ)))
  /-- Cell unit `SciHi` enclosures matching `export_lean_certs.py`. -/
  hUnit : SciHi.MemUpper
    ((modeNormConst c.mode / volReal) *
      Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)) / 2)) c.unitSci
  /-- Folded-head prime-block length `|P₀|` (0 if unfolded) and coprime modulus `K_fold`. -/
  foldBlockLen : ℕ
  foldCoprimeMod : ℕ
  hFoldCoprimeNe : foldCoprimeMod ≠ 0
  hFoldCoprimeCard : c.ordFoldPrime ≠ 0 → foldCoprimeMod.primeFactors.card ≤ foldBlockLen
  hFoldDelUnit : c.ordFoldPrime ≠ 0 →
    SciHi.MemUpper
      ((modeWeightMax c.mode * modeNormConst c.mode * ((c.bNum : ℝ) / (c.bDen : ℝ)) *
        (foldBlockLen : ℝ) / volReal) *
        Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)))) c.foldDelUnitSci
  hTreeChainUnit :
    SciHi.MemUpper
      (modeWeightMax c.mode * ((c.bNum : ℝ) / (c.bDen : ℝ)) *
        Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)) / 2)) c.treeChainUnitSci
  hTreeDelUnit :
    SciHi.MemUpper
      ((modeWeightMax c.mode * modeNormConst c.mode * ((c.bNum : ℝ) / (c.bDen : ℝ)) /
        volReal) *
        Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)))) c.treeDelUnitSci
  /-- Unsieved square-tail and endpoint discrepancy enclosures. -/
  hTail :
    (((c.bNum : ℝ) / (c.bDen : ℝ)) / (2 * volReal)) *
      (∑ q ∈ largePrimesReal N (Real.exp (((c.ordCap / 2 : ℕ) : ℝ) / (c.stepInv : ℝ))),
        (1 : ℝ) / ((q : ℝ) ^ 2)) ≤ (c.tailHi : ℝ) / (SCALE : ℝ)
  hEndpoint :
    ((3 * modeWeightMax c.mode * modeNormConst c.mode * ((c.aNum : ℝ) / (c.aDen : ℝ)) /
      volReal) *
      Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)) / 2)) ≤ (c.endpointOrdHi : ℝ) / (SCALE : ℝ)
  /-- Per-bin prime count & harmonic/square-harmonic mass enclosures on active bins `1 ≤ j ≤ max yBin (ordCap/2)`. -/
  hBinCount : ∀ j box, 1 ≤ j → j ≤ max c.yBin (c.ordCap / 2) → grid.bins.get j = some box →
    SciHi.MemUpper ((primeBinSet N c.stepInv j).card : ℝ) box.countSci
  hBinMass1 : ∀ j box, 1 ≤ j → j ≤ max c.yBin (c.ordCap / 2) → grid.bins.get j = some box →
    (∑ q ∈ primeBinSet N c.stepInv j, (1 : ℝ) / (Nat.totient q : ℝ)) ≤
      (box.massHi : ℝ) / (SCALE : ℝ)
  hBinMass2 : ∀ j box, 1 ≤ j → j ≤ max c.yBin (c.ordCap / 2) → grid.bins.get j = some box →
    (∑ q ∈ primeBinSet N c.stepInv j, (1 : ℝ) / (Nat.totient (q ^ 2) : ℝ)) ≤
      (box.squareMassHi : ℝ) / (SCALE : ℝ)
  /-- Lower-bound Rosser DP gap and (when `lowerMode = 0`) support-count enclosures. -/
  hLowerGap :
    (rosserExpectedGap (fun p => 1 / ((p : ℝ) - 1)) allPrimes).2 c.lowerCap ≤
      (c.lowerGapHi : ℝ) / (SCALE : ℝ)
  hLowerCount : c.lowerMode = 0 →
    SciHi.MemUpper (rosserSupportCount true c.lowerCap allPrimes : ℝ) c.lowerCountSci
  /-- Upper-bound plain/folded Rosser DP gap and support-count enclosures. -/
  hPlainRow : ∀ rowIdx dpId k gapHi countSci,
    dpTab.get rowIdx = some (.plain dpId k gapHi countSci) → dpId = c.dpCfgId →
    (rosserExpectedGap (fun p => 1 / ((p : ℝ) - 1)) allPrimes).1 k ≤ (gapHi : ℝ) / (SCALE : ℝ) ∧
    SciHi.MemUpper (rosserSupportCount false k allPrimes : ℝ) countSci
  hFoldedGap : ∀ rowIdx dpId k md gapHi fCountSci fDegSci,
    dpTab.get rowIdx = some (.folded dpId k md gapHi fCountSci fDegSci) → dpId = c.dpCfgId →
    (rosserExpectedGap (fun p => 1 / ((p : ℝ) - 1)) allPrimes).1 k ≤ (gapHi : ℝ) / (SCALE : ℝ)
  /-- Concrete `OddStoppingTree` table & odd-prime enumeration for pruned-tree bins (`zBin ≤ 6 * stepInv`),
      scoped strictly to entries matching `tm.numPrimes = allPrimes.length` (Rigor Fix #1). -/
  treeOf    : ℕ → OddStoppingTree
  treePrime : ℕ → ℕ
  hPrunedNumPrimes : ∀ pPower j rowIdx md treeIdx totNoExtraHi tm,
    CellUsesRow c pPower j rowIdx →
    dpTab.get rowIdx = some (.pruned md treeIdx totNoExtraHi) →
    grids.treeMetaTab.get treeIdx = some tm →
    tm.numPrimes = allPrimes.length
  hTreeEntry : ∀ treeIdx tm, grids.treeMetaTab.get treeIdx = some tm →
    c.zBin ≤ 6 * c.stepInv →
    tm.numPrimes = allPrimes.length →
      OddStoppingTree.WellFormed tm.numPrimes (treeOf treeIdx) ∧
      OddStoppingTree.treeExactMaxWeight tm.numPrimes (treeOf treeIdx) ≤ tm.wCap ∧
      (∀ i < tm.numPrimes, (treePrime i).Prime ∧ 3 ≤ treePrime i) ∧
      (∀ i < tm.numPrimes, (treePrime i : ℝ) ≤ Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))) ∧
      (∀ i < tm.numPrimes, ∀ j < tm.numPrimes, i ≠ j → treePrime i ≠ treePrime j) ∧
      (∀ r : ℕ, r.Prime → ¬ r ∣ N →
        ((r : ℝ) ≤ Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ)) ↔ ∃ i < tm.numPrimes, treePrime i = r)) ∧
      OddStoppingTree.normalizedTreeGap (fun i => 1 / ((treePrime i : ℝ) - 1)) tm.numPrimes tm.numPrimes
        (treeOf treeIdx) ≤ (tm.gapHi : ℝ) / (SCALE : ℝ)

/-- Analytic progression explicit-formula & character-regrouping remainder hypothesis for a cell `c`
    at even `N`, matching `OrdinaryProgression.lean` (for BOTH `.quad` and `.linear`). -/
structure ProgressionBoundHyp (grids : SharedPrimeGrids) (grid : SharedPrimeGrid)
    (dpTab : DpRowTab) (c : FiniteCellCert) (N : ℕ)
    (hGrid : PrimeGridHyp grids grid dpTab c N) : Prop where
  /-- Plain arithmetic-progression error bound: for any divisor `d` in the lower Rosser support
      `RosserDivisor true c.lowerCap primesN`, `|progressionRem c.mode N d| ≤ (ordCoeffAt grid c c.lowerCap / SCALE) * √N`. -/
  hPlainLower : c.lowerMode = 0 →
    0 ≤ ordCoeffAt grid c c.lowerCap ∧
    ∀ d : ℕ, RosserDivisor true c.lowerCap (hGrid.allPrimes.filter (fun q => decide (¬ q.1 ∣ N))) d →
      |progressionRem c.mode N d| ≤
        ((ordCoeffAt grid c c.lowerCap : ℝ) / (SCALE : ℝ)) * Real.sqrt (N : ℝ)
  /-- Plain upper arithmetic-progression error bound for active bin `j ≥ zBin + 1`, `pPower ∈ {1, 2}`,
      capacity `k`, and Rosser-supported divisor `d` (`cost(d) ≤ k`). -/
  hPlainUpper : ∀ j pPower k, c.zBin + 1 ≤ j → (pPower = 1 ∨ pPower = 2) → pPower * j + k ≤ c.ordCap →
    0 ≤ ordCoeffAt grid c (k + pPower * j) ∧
    ∀ q ∈ primeBinSet N c.stepInv j,
      ∀ d : ℕ, RosserDivisor false k (hGrid.allPrimes.filter (fun r => decide (¬ r.1 ∣ N))) d →
        |progressionRem c.mode N (q ^ pPower * d)| ≤
          ((ordCoeffAt grid c (k + pPower * j) : ℝ) / (SCALE : ℝ)) * Real.sqrt (N : ℝ)
  /-- Folded-head lower-bound remainder (level `lowerMode = 1` & quadratic moment `lowerMode = 2`,
      after applying `folded_conductor_div_VN_le` on the small-prime block `P₀`). -/
  hFoldedLower1 : c.lowerMode = 1 →
    0 ≤ ordCoeffAt grid c c.lowerCap ∧
    |rosserDivisorSum (fun d => progressionRemCoprime c.mode N hGrid.foldCoprimeMod d) true c.lowerCap
      (hGrid.allPrimes.filter (fun q => decide (¬ q.1 ∣ N)))| /
      (modeVolumeX c.mode (N : ℝ) * sieveVolume N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ)))) ≤
      (((modeNormConst c.mode / hGrid.volReal) *
          Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)) / 2)) *
        (((ordCoeffAt grid c c.lowerCap : ℝ) / (SCALE : ℝ)) * c.lowerFoldCntSci.val))
  hFoldedLower2 : c.lowerMode = 2 → c.mode = .quad →
    |rosserDivisorSum (fun d => progressionRemCoprime c.mode N hGrid.foldCoprimeMod d) true c.lowerCap
      (hGrid.allPrimes.filter (fun q => decide (¬ q.1 ∣ N)))| /
      (modeVolumeX c.mode (N : ℝ) * sieveVolume N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ)))) ≤
      (((modeNormConst c.mode / hGrid.volReal) *
          Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)) / 2)) *
        (((((GridI.ofRatParts 3 5).hi + c.extraHi : ℤ) : ℝ) / (SCALE : ℝ)) * c.lowerFoldCntSci.val +
          modeDegSlope .quad c.stepInv * c.lowerFoldDegSci.val))
  /-- Folded-head upper-bound remainder on active bin `j ≥ zBin + 1`, `pPower ∈ {1, 2}`, mode `md ∈ {0, 1, 2}`
      (with Rigor Fix #2 `φ*` deletion contraction for `md = 2`). -/
  hFoldedUpper : ∀ j box rowIdx dpId k md gapHi fCountSci fDegSci pPower,
    c.zBin + 1 ≤ j → (pPower = 1 ∨ pPower = 2) →
    grid.bins.get j = some box →
    dpTab.get rowIdx = some (.folded dpId k md gapHi fCountSci fDegSci) →
    dpId = c.dpCfgId → pPower * j + k ≤ c.ordCap → c.ordFoldPrime ≠ 0 →
    md ≤ 2 → (md = 1 → c.mode = .quad) → (md = 2 → c.mode = .quad) →
    let primesN := hGrid.allPrimes.filter (fun r => decide (¬ r.1 ∣ N))
    let qCoeff : ℤ :=
      if md = 2 then qBaseNoExtraOf box pPower true + c.extraHi
      else if md = 1 then qBaseNoExtraOf box pPower false + c.extraHi
      else ordCoeffAt grid c (pPower * j + k)
    0 ≤ qCoeff ∧
    (∑ q ∈ primeBinSet N c.stepInv j,
      |rosserDivisorSum (fun d => progressionRemCoprime c.mode N hGrid.foldCoprimeMod (q ^ pPower * d)) false k primesN|) /
      (modeVolumeX c.mode (N : ℝ) * sieveVolume N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ)))) ≤
      (((modeNormConst c.mode / hGrid.volReal) *
          Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)) / 2)) *
        (((primeBinSet N c.stepInv j).card : ℝ) *
          (if md = 0 then ((qCoeff : ℝ) / (SCALE : ℝ)) * fCountSci.val
           else ((qCoeff : ℝ) / (SCALE : ℝ)) * fCountSci.val +
                modeDegSlope c.mode c.stepInv * fDegSci.val)))
  /-- Pruned stopping-tree upper-bound remainder on active bin `j ≥ zBin + 1`, `pPower ∈ {1, 2}`,
      mode `md ∈ {0, 1, 2}`, bound to `hGrid.treeOf treeIdx` and `hGrid.treePrime` for a row actually
      occurring in cell `c` (Rigor Fix #1). -/
  hPrunedUpper : ∀ j box rowIdx treeIdx tm md totNoExtraHi pPower,
    c.zBin + 1 ≤ j → (pPower = 1 ∨ pPower = 2) → pPower * j ≤ c.ordCap →
    grid.bins.get j = some box →
    dpTab.get rowIdx = some (.pruned md treeIdx totNoExtraHi) →
    CellUsesRow c pPower j rowIdx →
    grids.treeMetaTab.get treeIdx = some tm →
    c.zBin ≤ 6 * c.stepInv → md ≤ 2 → (md = 2 → c.mode = .quad) →
    tm.numPrimes = hGrid.allPrimes.length →
    let T := hGrid.treeOf treeIdx
    let ps := hGrid.treePrime
    let exCh : ℕ := if tm.numPrimes > 16 then tm.numPrimes - 16 else 0
    let baseCoeff : ℤ :=
      if md = 2 then qBaseNoExtraOf box pPower true + c.extraHi
      else if md = 1 then
        match c.mode with
        | .quad => qBaseNoExtraOf box pPower false + c.extraHi
        | .linear => linearOrdCoeffHi c.bNum c.bDen (pPower * j) c.stepInv
      else totNoExtraHi + (match c.mode with | .quad => c.extraHi | .linear => 0)
    let chReal : ℝ :=
      (modeWeightMax c.mode * ((c.bNum : ℝ) / (c.bDen : ℝ)) *
        Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)) / 2)) * ((tm.wCap * exCh : ℕ) : ℝ)
    0 ≤ baseCoeff ∧
    (∑ q ∈ primeBinSet N c.stepInv j,
      |treeDivisorSum ps (fun d => if Nat.Coprime d N then
        progressionRemCoprime c.mode N (treeCoprimeMod ps tm.numPrimes N) (q ^ pPower * d) else 0) T|) /
      (modeVolumeX c.mode (N : ℝ) * sieveVolume N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ)))) ≤
      (((modeNormConst c.mode / hGrid.volReal) *
          Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)) / 2)) *
        (((primeBinSet N c.stepInv j).card : ℝ) *
          (if md = 2 then
             (((baseCoeff : ℝ) / (SCALE : ℝ) + chReal) * tm.primMass.val +
               modeLogSlope c.mode * tm.logPrim.val)
           else if md = 1 then
             (((baseCoeff : ℝ) / (SCALE : ℝ) + chReal) * tm.absMass.val +
               modeLogSlope c.mode * tm.logAbs.val)
           else
             (((baseCoeff : ℝ) / (SCALE : ℝ) + chReal) * tm.absMass.val))))

/-! ## Section 6: Soundness of `CertTypes` Ordinary Evaluator (`evalOrdinaryBin`, `checkWitRunTree`, `lowerLo`) -/

private theorem sciHi_mant_nonneg_of_isWF {a : SciHi} (ha : a.isWF = true) : 0 ≤ a.mant := by
  unfold SciHi.isWF at ha
  simp only [bleInt_eq, bltInt_eq, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at ha
  rcases ha with ⟨hm, _⟩ | ⟨hm, _⟩
  · lia
  · have hS := SCALE_nonneg; lia

private theorem sciHi_val_nonneg_of_isWF {a : SciHi} (ha : a.isWF = true) : 0 ≤ a.val :=
  mul_nonneg (by exact_mod_cast sciHi_mant_nonneg_of_isWF ha) (zpow_nonneg ten_pos_ob.le _)

private theorem sciHi_self_mem_of_isWF {a : SciHi} (ha : a.isWF = true) :
    SciHi.MemUpper a.val a :=
  ⟨sciHi_mant_nonneg_of_isWF ha, le_rfl⟩

/-- Coprimality of `q ^ pPower` (for `q` in bin `j ≥ c.zBin + 1`) with every prime `≤ exp(c.zBin / c.stepInv)`. -/
private theorem coprime_bin_pow_of_gt_zBin {N stepInv zBin j pPower q r : ℕ}
    (hsi : 0 < stepInv) (hj : zBin + 1 ≤ j)
    (hq : q ∈ primeBinSet N stepInv j) (hr_prime : r.Prime)
    (hrZ : (r : ℝ) ≤ Real.exp ((zBin : ℝ) / (stepInv : ℝ))) :
    Nat.Coprime r (q ^ pPower) := by
  simp only [primeBinSet, Finset.mem_filter] at hq
  have hsiR : (0 : ℝ) < (stepInv : ℝ) := Nat.cast_pos.mpr hsi
  have hle : (zBin : ℝ) / (stepInv : ℝ) ≤ ((j - 1 : ℕ) : ℝ) / (stepInv : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast (by lia : zBin ≤ j - 1)) hsiR.le
  have hr_lt_q : (r : ℝ) < (q : ℝ) :=
    lt_of_le_of_lt (hrZ.trans (Real.exp_le_exp.mpr hle)) hq.2.2.2.1
  have hr_ne_q : r ≠ q := fun heq => by subst heq; linarith
  have hcop : Nat.Coprime r q :=
    hr_prime.coprime_iff_not_dvd.mpr fun hd =>
      hr_ne_q ((Nat.prime_dvd_prime_iff_eq hr_prime hq.2.1).mp hd)
  exact hcop.pow_right pPower

/-- Helper: `√N / (X(mode, N) * V_N(Z)) ≤ (modeNormConst mode / v) * exp(-a / 2)` for `a ≤ Real.log N`. -/
private theorem sqrt_div_XV_le_unit (mode : WeightMode) {N : ℕ} (hN : 0 < N)
    {a v VNz : ℝ} (hlo : a ≤ Real.log (N : ℝ)) (hv : 0 < v) (hvol : v ≤ VNz) :
    Real.sqrt (N : ℝ) / (modeVolumeX mode (N : ℝ) * VNz) ≤
      (modeNormConst mode / v) * Real.exp (-a / 2) := by
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hVN : 0 < VNz := lt_of_lt_of_le hv hvol
  have hnc := modeNormConst_pos mode
  have hsqrt_eq : Real.sqrt (N : ℝ) / (N : ℝ) = Real.exp (-Real.log (N : ℝ) / 2) := by
    have hsq : Real.exp (Real.log (N : ℝ) / 2) = Real.sqrt (N : ℝ) := by
      have h2 : Real.exp (Real.log (N : ℝ) / 2) ^ 2 = (N : ℝ) := by
        rw [← Real.exp_nat_mul]
        have he : ((2 : ℕ) : ℝ) * (Real.log (N : ℝ) / 2) = Real.log (N : ℝ) := by push_cast; ring
        rw [he, Real.exp_log hNR]
      conv_rhs => rw [← h2]
      rw [Real.sqrt_sq (Real.exp_pos _).le]
    have hneg : Real.exp (-Real.log (N : ℝ) / 2) = (Real.sqrt (N : ℝ))⁻¹ := by
      rw [show -Real.log (N : ℝ) / 2 = -(Real.log (N : ℝ) / 2) by ring, Real.exp_neg, hsq]
    rw [hneg]
    have hsp : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNR
    have hm : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNR.le
    field_simp [hsp.ne', hNR.ne']
    linarith
  have hexp_le : Real.exp (-Real.log (N : ℝ) / 2) ≤ Real.exp (-a / 2) :=
    Real.exp_le_exp.mpr (by linarith)
  have hdiv_v : modeNormConst mode / VNz ≤ modeNormConst mode / v :=
    div_le_div_of_nonneg_left hnc.le hv hvol
  have hlhs : Real.sqrt (N : ℝ) / (modeVolumeX mode (N : ℝ) * VNz) =
      (modeNormConst mode / VNz) * (Real.sqrt (N : ℝ) / (N : ℝ)) := by
    unfold modeVolumeX; field_simp [hnc.ne', hNR.ne', hVN.ne']
  rw [hlhs, hsqrt_eq]
  exact mul_le_mul hdiv_v hexp_le (Real.exp_pos _).le (div_nonneg hnc.le hv.le)

private theorem of_ite_none_eq_some {α : Type*} {P : Prop} [Decidable P] {o : Option α} {x : α}
    (h : (if P then none else o) = some x) : ¬ P ∧ o = some x := by
  by_cases hP : P
  · simp [hP] at h
  · exact ⟨hP, by simpa [hP] using h⟩

private theorem of_option_bind_eq_some {α β : Type} {o : Option α} {f : α → Option β} {y : β}
    (h : (o >>= f) = some y) : ∃ x, o = some x ∧ f x = some y := by
  cases o with
  | none => cases h
  | some x => exact ⟨x, rfl, h⟩

private theorem evalOrdinaryBin_plain_sound
    {grids : SharedPrimeGrids} {grid : SharedPrimeGrid} {dpTab : DpRowTab} {c : FiniteCellCert}
    {N j rowIdx pPower dpId k : ℕ} {box : PrimeBinData} {gapHi bHi : ℤ} {countSci : SciHi}
    (heven : Even N) (hN : 0 < N)
    (hsi : 0 < c.stepInv) (hvolPos : 0 < c.volumeLo)
    (hlo : (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ))
    (hj : c.zBin + 1 ≤ j) (hjHi : j ≤ max c.yBin (c.ordCap / 2)) (hpPow : pPower = 1 ∨ pPower = 2)
    (hgetBox : grid.bins.get j = some box) (hgetRow : dpTab.get rowIdx = some (.plain dpId k gapHi countSci))
    (hGrid : PrimeGridHyp grids grid dpTab c N)
    (hProg : ProgressionBoundHyp grids grid dpTab c N hGrid)
    (heval : evalOrdinaryBin grids grid c
      (match c.mode with
       | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 (193 * c.stepInv)).hi
       | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 (80 * c.stepInv)).hi)
      (match c.mode with
       | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 193).hi
       | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 80).hi)
      box j pPower (.plain dpId k gapHi countSci) = some bHi) :
    let Z := Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))
    (∑ q ∈ primeBinSet N c.stepInv j, sievedVonMangoldtDvd c.mode N Z (q ^ pPower)) ≤
      ((bHi : ℝ) / (SCALE : ℝ)) * (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z) := by
  intro Z
  have hS := SCALE_real_pos
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hVN_pos : 0 < sieveVolume N Z := sieveVolume_pos_of_even heven Z
  have hXV_pos : 0 < modeVolumeX c.mode (N : ℝ) * sieveVolume N Z :=
    mul_pos (modeVolumeX_pos c.mode hNR) hVN_pos
  have _ := hvolPos
  have hv_pos : (0 : ℝ) < hGrid.volReal := hGrid.hVolPos
  have hMass_le : (∑ q ∈ primeBinSet N c.stepInv j, (1 : ℝ) / (Nat.totient (q ^ pPower) : ℝ)) ≤
      ((if pPower == 1 then box.massHi else box.squareMassHi : ℤ) : ℝ) / (SCALE : ℝ) := by
    rcases hpPow with rfl | rfl
    · simpa using hGrid.hBinMass1 j box (by lia) hjHi hgetBox
    · simpa using hGrid.hBinMass2 j box (by lia) hjHi hgetBox
  have hMass_nn : 0 ≤ ∑ q ∈ primeBinSet N c.stepInv j, (1 : ℝ) / (Nat.totient (q ^ pPower) : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hMassHi_nn : 0 ≤ (if pPower == 1 then box.massHi else box.squareMassHi) := by
    have hle := hMass_nn.trans hMass_le
    have hmul := (div_nonneg_iff.mp hle).resolve_right (fun h => by linarith [h.2])
    exact_mod_cast hmul.1
  have hBinCnt := hGrid.hBinCount j box (by lia) hjHi hgetBox
  set unitReal : ℝ :=
    (modeNormConst c.mode / hGrid.volReal) *
      Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)) / 2)
  have hunit_nn : 0 ≤ unitReal := by
    dsimp [unitReal]; exact mul_nonneg (div_nonneg (modeNormConst_pos c.mode).le hv_pos.le) (Real.exp_pos _).le
  have hsqrt_le_unit : Real.sqrt (N : ℝ) / (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z) ≤ unitReal :=
    sqrt_div_XV_le_unit c.mode hN hlo hv_pos hGrid.hVolLo
  unfold evalOrdinaryBin at heval
  dsimp only at heval
  obtain ⟨_, heval⟩ := of_ite_none_eq_some heval
  obtain ⟨hocc, heval⟩ := of_ite_none_eq_some heval
  obtain ⟨hbad, heval⟩ := of_ite_none_eq_some heval
  have hocc_le : pPower * j ≤ c.ordCap := le_of_not_gt hocc
  have ⟨hdpId, hk_rem, hgap_nn, _⟩ :
      dpId = c.dpCfgId ∧ k ≤ c.ordCap - pPower * j ∧ 0 ≤ gapHi ∧ countSci.isWF = true := by
    simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, bltInt_eq,
      Bool.not_eq_true', not_or, not_ne_iff, not_lt, Bool.not_eq_false] at hbad
    exact ⟨hbad.1.1.1, hbad.1.1.2, hbad.1.2, hbad.2⟩
  have hkj_le : pPower * j + k ≤ c.ordCap := by lia
  cases hfee : (c.unitSci.mul (((SciHi.ofScaled12 (ordCoeffAt grid c (k + pPower * j))).mul
      box.countSci).mul countSci)).toScaleHi with
  | none => rw [hfee] at heval; cases heval
  | some fee =>
    rw [hfee] at heval; dsimp only at heval; injection heval with hb; subst hb
    obtain ⟨hgap_encl, hcnt_encl⟩ := hGrid.hPlainRow rowIdx dpId k gapHi countSci hgetRow hdpId
    obtain ⟨hcoeff_nn, hrem_bd⟩ := hProg.hPlainUpper j pPower k hj hpPow hkj_le
    have hcoeff_nnR : (0 : ℝ) ≤ (ordCoeffAt grid c (k + pPower * j) : ℝ) / (SCALE : ℝ) :=
      div_nonneg (by exact_mod_cast hcoeff_nn) hS.le
    set primesN := hGrid.allPrimes.filter (fun r => decide (¬ r.1 ∣ N))
    have hper_q : ∀ q ∈ primeBinSet N c.stepInv j,
        sievedVonMangoldtDvd c.mode N Z (q ^ pPower) ≤
          (modeVolumeX c.mode (N : ℝ) / (Nat.totient (q ^ pPower) : ℝ)) * sieveVolume N Z *
            (1 + (rosserExpectedGap (fun p => 1 / ((p : ℝ) - 1)) hGrid.allPrimes).1 k) +
          (rosserSupportCount false k hGrid.allPrimes : ℝ) *
            (((ordCoeffAt grid c (k + pPower * j) : ℝ) / (SCALE : ℝ)) * Real.sqrt (N : ℝ)) := by
      intro q hq
      have hq_cop : ∀ r ∈ hGrid.allPrimes, Nat.Coprime r.1 (q ^ pPower) := fun r hr =>
        coprime_bin_pow_of_gt_zBin hsi hj hq (hGrid.hPrimes3 r hr).1 (hGrid.hPrimesLe r hr)
      have hup := rosser_upper_sieve_bound c.mode heven hGrid.hSorted hGrid.hPrimes3 hGrid.hNodup
        hGrid.hCover hq_cop k
      have hrem_abs : |rosserDivisorSum (fun d => progressionRem c.mode N (q ^ pPower * d)) false k primesN| ≤
          (rosserSupportCount false k hGrid.allPrimes : ℝ) *
            (((ordCoeffAt grid c (k + pPower * j) : ℝ) / (SCALE : ℝ)) * Real.sqrt (N : ℝ)) := by
        have h1 := abs_rosserDivisorSum_le_supportCount
          (fun d => progressionRem c.mode N (q ^ pPower * d)) primesN
          (mul_nonneg hcoeff_nnR (Real.sqrt_nonneg _)) false k (hrem_bd q hq)
        have h2 : (rosserSupportCount false k primesN : ℝ) ≤ (rosserSupportCount false k hGrid.allPrimes : ℝ) := by
          exact_mod_cast rosserSupportCount_filter_le (fun r => decide (¬ r.1 ∣ N)) hGrid.allPrimes false k
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (mul_nonneg hcoeff_nnR (Real.sqrt_nonneg _)))
      linarith
    have hsum := Finset.sum_le_sum hper_q
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
    have hmain_rew :
        (∑ q ∈ primeBinSet N c.stepInv j,
          (modeVolumeX c.mode (N : ℝ) / (Nat.totient (q ^ pPower) : ℝ)) * sieveVolume N Z *
            (1 + (rosserExpectedGap (fun p => 1 / ((p : ℝ) - 1)) hGrid.allPrimes).1 k)) =
        ((∑ q ∈ primeBinSet N c.stepInv j, (1 : ℝ) / (Nat.totient (q ^ pPower) : ℝ)) *
          (1 + (rosserExpectedGap (fun p => 1 / ((p : ℝ) - 1)) hGrid.allPrimes).1 k)) *
          (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z) := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => by ring
    have hgap_nnR : 0 ≤ (rosserExpectedGap (fun p => 1 / ((p : ℝ) - 1)) hGrid.allPrimes).1 k :=
      (rosserExpectedGap_nonneg hGrid.allPrimes fun r hr => by
        have h3 : (3 : ℝ) ≤ (r.1 : ℝ) := by exact_mod_cast (hGrid.hPrimes3 r hr).2
        exact ⟨div_nonneg zero_le_one (by linarith), by rw [div_lt_one (by linarith)]; linarith⟩).1 k
    have hmain_encl := mul_one_add_le_ceilDiv_scale hMass_nn (by linarith) hMassHi_nn hMass_le hgap_encl
    have hcoeff_mem : SciHi.MemUpper ((ordCoeffAt grid c (k + pPower * j) : ℝ) / (SCALE : ℝ))
        (SciHi.ofScaled12 (ordCoeffAt grid c (k + pPower * j))) :=
      sciHi_ofScaled12_mem hcoeff_nnR le_rfl
    have hprod_nn : 0 ≤ (((ordCoeffAt grid c (k + pPower * j) : ℝ) / (SCALE : ℝ)) *
        ((primeBinSet N c.stepInv j).card : ℝ)) *
        (rosserSupportCount false k hGrid.allPrimes : ℝ) :=
      mul_nonneg (mul_nonneg hcoeff_nnR (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have hfee_mem := SciHi.toScaleHi_mem
      (SciHi.mul_mem hunit_nn hprod_nn hGrid.hUnit
        (SciHi.mul_mem (mul_nonneg hcoeff_nnR (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
          (SciHi.mul_mem hcoeff_nnR (Nat.cast_nonneg _) hcoeff_mem hBinCnt)
          hcnt_encl)) hfee
    have hrem_encl :
        ((primeBinSet N c.stepInv j).card : ℝ) *
          ((rosserSupportCount false k hGrid.allPrimes : ℝ) *
            (((ordCoeffAt grid c (k + pPower * j) : ℝ) / (SCALE : ℝ)) * Real.sqrt (N : ℝ))) ≤
          ((fee : ℝ) / (SCALE : ℝ)) * (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z) := by
      rw [← div_le_iff₀ hXV_pos]
      calc
        ((primeBinSet N c.stepInv j).card : ℝ) *
            ((rosserSupportCount false k hGrid.allPrimes : ℝ) *
              (((ordCoeffAt grid c (k + pPower * j) : ℝ) / (SCALE : ℝ)) * Real.sqrt (N : ℝ))) /
            (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z)
            = (Real.sqrt (N : ℝ) / (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z)) *
                ((((ordCoeffAt grid c (k + pPower * j) : ℝ) / (SCALE : ℝ)) *
                  ((primeBinSet N c.stepInv j).card : ℝ)) *
                  (rosserSupportCount false k hGrid.allPrimes : ℝ)) := by ring
        _ ≤ unitReal *
              ((((ordCoeffAt grid c (k + pPower * j) : ℝ) / (SCALE : ℝ)) *
                ((primeBinSet N c.stepInv j).card : ℝ)) *
                (rosserSupportCount false k hGrid.allPrimes : ℝ)) :=
              mul_le_mul_of_nonneg_right hsqrt_le_unit hprod_nn
        _ ≤ (fee : ℝ) / (SCALE : ℝ) := hfee_mem
    rw [hmain_rew] at hsum
    have hmain_mul := mul_le_mul_of_nonneg_right hmain_encl hXV_pos.le
    push_cast
    rw [add_div, add_mul]
    linarith

private theorem evalOrdinaryBin_folded_sound
    {grids : SharedPrimeGrids} {grid : SharedPrimeGrid} {dpTab : DpRowTab} {c : FiniteCellCert}
    {N j rowIdx pPower dpId k md : ℕ} {box : PrimeBinData} {gapHi bHi : ℤ} {fCountSci fDegSci : SciHi}
    (heven : Even N) (hN : 0 < N)
    (hsi : 0 < c.stepInv) (hvolPos : 0 < c.volumeLo)
    (hlo : (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ))
    (hhi : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ))
    (hj : c.zBin + 1 ≤ j) (hjHi : j ≤ max c.yBin (c.ordCap / 2)) (hpPow : pPower = 1 ∨ pPower = 2)
    (hgetBox : grid.bins.get j = some box)
    (hgetRow : dpTab.get rowIdx = some (.folded dpId k md gapHi fCountSci fDegSci))
    (hGrid : PrimeGridHyp grids grid dpTab c N)
    (hProg : ProgressionBoundHyp grids grid dpTab c N hGrid)
    (heval : evalOrdinaryBin grids grid c
      (match c.mode with
       | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 (193 * c.stepInv)).hi
       | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 (80 * c.stepInv)).hi)
      (match c.mode with
       | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 193).hi
       | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 80).hi)
      box j pPower (.folded dpId k md gapHi fCountSci fDegSci) = some bHi) :
    let Z := Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))
    (∑ q ∈ primeBinSet N c.stepInv j, sievedVonMangoldtDvd c.mode N Z (q ^ pPower)) ≤
      ((bHi : ℝ) / (SCALE : ℝ)) * (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z) := by
  intro Z
  have hS := SCALE_real_pos
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hVN_pos : 0 < sieveVolume N Z := sieveVolume_pos_of_even heven Z
  have hXV_pos : 0 < modeVolumeX c.mode (N : ℝ) * sieveVolume N Z :=
    mul_pos (modeVolumeX_pos c.mode hNR) hVN_pos
  have _ := hvolPos
  have hv_pos : (0 : ℝ) < hGrid.volReal := hGrid.hVolPos
  have hwm_pos : 0 < modeWeightMax c.mode := modeWeightMax_pos c.mode
  have hnc_pos : 0 < modeNormConst c.mode := modeNormConst_pos c.mode
  have hMass_le : (∑ q ∈ primeBinSet N c.stepInv j, (1 : ℝ) / (Nat.totient (q ^ pPower) : ℝ)) ≤
      ((if pPower == 1 then box.massHi else box.squareMassHi : ℤ) : ℝ) / (SCALE : ℝ) := by
    rcases hpPow with rfl | rfl
    · simpa using hGrid.hBinMass1 j box (by lia) hjHi hgetBox
    · simpa using hGrid.hBinMass2 j box (by lia) hjHi hgetBox
  have hMass_nn : 0 ≤ ∑ q ∈ primeBinSet N c.stepInv j, (1 : ℝ) / (Nat.totient (q ^ pPower) : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hMassHi_nn : 0 ≤ (if pPower == 1 then box.massHi else box.squareMassHi) := by
    have hle := hMass_nn.trans hMass_le
    have hmul := (div_nonneg_iff.mp hle).resolve_right (fun h => by linarith [h.2])
    exact_mod_cast hmul.1
  have hBinCnt := hGrid.hBinCount j box (by lia) hjHi hgetBox
  set unitReal : ℝ :=
    (modeNormConst c.mode / hGrid.volReal) *
      Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)) / 2)
  have hunit_nn : 0 ≤ unitReal := by
    dsimp [unitReal]; exact mul_nonneg (div_nonneg hnc_pos.le hv_pos.le) (Real.exp_pos _).le
  unfold evalOrdinaryBin at heval
  dsimp only at heval
  obtain ⟨_, heval⟩ := of_ite_none_eq_some heval
  obtain ⟨hocc, heval⟩ := of_ite_none_eq_some heval
  obtain ⟨h1, heval⟩ := of_ite_none_eq_some heval
  obtain ⟨h2, heval⟩ := of_ite_none_eq_some heval
  obtain ⟨h3, heval⟩ := of_ite_none_eq_some heval
  obtain ⟨h4, heval⟩ := of_ite_none_eq_some heval
  have hocc_le : pPower * j ≤ c.ordCap := le_of_not_gt hocc
  have ⟨hdpId, hk_rem, hfold_ne, hgap_nn⟩ :
      dpId = c.dpCfgId ∧ k ≤ c.ordCap - pPower * j ∧ c.ordFoldPrime ≠ 0 ∧ 0 ≤ gapHi := by
    simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, beq_iff_eq, bltInt_eq,
      not_or, not_ne_iff, not_lt] at h1
    exact ⟨h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩
  have ⟨hfc_wf, hfd_wf, hmd_le2⟩ : fCountSci.isWF = true ∧ fDegSci.isWF = true ∧ md ≤ 2 := by
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      not_or, Bool.not_eq_false, not_lt] at h2
    exact ⟨h2.1.1, h2.1.2, h2.2⟩
  have hmd2_quad : md = 2 → c.mode = .quad := fun hm2 => by
    by_contra hnq; exact h3 (by simp [hm2, hnq])
  have hmd1_quad : md = 1 → c.mode = .quad := fun hm1 => by
    by_contra hnq; exact h4 (by simp [hm1, hnq])
  have hkj_le : pPower * j + k ≤ c.ordCap := by lia
  cases hdel : (c.foldDelUnitSci.mul box.countSci).toScaleHi with
  | none => rw [hdel] at heval; cases heval
  | some delHi =>
    rw [hdel] at heval; dsimp only at heval
    set energySci : SciHi :=
      if md == 2 then
        ((SciHi.ofScaled12 (qBaseNoExtraOf box pPower true + c.extraHi)).mul fCountSci).add
          ((match c.mode with
            | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 (193 * c.stepInv)).hi
            | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 (80 * c.stepInv)).hi).mul fDegSci)
      else if md == 1 then
        ((SciHi.ofScaled12 (qBaseNoExtraOf box pPower false + c.extraHi)).mul fCountSci).add
          ((match c.mode with
            | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 (193 * c.stepInv)).hi
            | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 (80 * c.stepInv)).hi).mul fDegSci)
      else
        (SciHi.ofScaled12 (ordCoeffAt grid c (pPower * j + k))).mul fCountSci
    cases hfee : (c.unitSci.mul (box.countSci.mul energySci)).toScaleHi with
    | none => rw [hfee] at heval; cases heval
    | some fee =>
      rw [hfee] at heval; dsimp only at heval; injection heval with hb; subst hb
      have hgap_encl := hGrid.hFoldedGap rowIdx dpId k md gapHi fCountSci fDegSci hgetRow hdpId
      obtain ⟨hqC_nn, hrem_fold⟩ := hProg.hFoldedUpper j box rowIdx dpId k md gapHi fCountSci fDegSci
        pPower hj hpPow hgetBox hgetRow hdpId hkj_le hfold_ne hmd_le2 hmd1_quad hmd2_quad
      set primesN := hGrid.allPrimes.filter (fun r => decide (¬ r.1 ∣ N))
      set K := hGrid.foldCoprimeMod
      have hK_ne : K ≠ 0 := hGrid.hFoldCoprimeNe
      have hK_card : (K.primeFactors.card : ℝ) ≤ (hGrid.foldBlockLen : ℝ) := by
        exact_mod_cast hGrid.hFoldCoprimeCard hfold_ne
      have hsum_up :
          (∑ q ∈ primeBinSet N c.stepInv j, sievedVonMangoldtDvd c.mode N Z (q ^ pPower)) ≤
            ((primeBinSet N c.stepInv j).card : ℝ) *
              (modeWeightMax c.mode * Real.log (N : ℝ) * (K.primeFactors.card : ℝ)) +
            ((∑ q ∈ primeBinSet N c.stepInv j, (1 : ℝ) / (Nat.totient (q ^ pPower) : ℝ)) *
              (1 + (rosserExpectedGap (fun p => 1 / ((p : ℝ) - 1)) hGrid.allPrimes).1 k)) *
              (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z) +
            ∑ q ∈ primeBinSet N c.stepInv j,
              |rosserDivisorSum (fun d => progressionRemCoprime c.mode N K (q ^ pPower * d)) false k primesN| := by
        have hper_q : ∀ q ∈ primeBinSet N c.stepInv j,
            sievedVonMangoldtDvd c.mode N Z (q ^ pPower) ≤
              modeWeightMax c.mode * Real.log (N : ℝ) * (K.primeFactors.card : ℝ) +
              (modeVolumeX c.mode (N : ℝ) / (Nat.totient (q ^ pPower) : ℝ)) * sieveVolume N Z *
                (1 + (rosserExpectedGap (fun p => 1 / ((p : ℝ) - 1)) hGrid.allPrimes).1 k) +
              |rosserDivisorSum (fun d => progressionRemCoprime c.mode N K (q ^ pPower * d)) false k primesN| := by
          intro q hq
          have hq_cop : ∀ r ∈ hGrid.allPrimes, Nat.Coprime r.1 (q ^ pPower) := fun r hr =>
            coprime_bin_pow_of_gt_zBin hsi hj hq (hGrid.hPrimes3 r hr).1 (hGrid.hPrimesLe r hr)
          exact rosser_upper_sieve_bound_coprime c.mode heven hN hGrid.hSorted hGrid.hPrimes3
            hGrid.hNodup hGrid.hCover hq_cop k hK_ne
        have hs := Finset.sum_le_sum hper_q
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hs
        have hrew :
            (∑ q ∈ primeBinSet N c.stepInv j,
              (modeVolumeX c.mode (N : ℝ) / (Nat.totient (q ^ pPower) : ℝ)) * sieveVolume N Z *
                (1 + (rosserExpectedGap (fun p => 1 / ((p : ℝ) - 1)) hGrid.allPrimes).1 k)) =
            ((∑ q ∈ primeBinSet N c.stepInv j, (1 : ℝ) / (Nat.totient (q ^ pPower) : ℝ)) *
              (1 + (rosserExpectedGap (fun p => 1 / ((p : ℝ) - 1)) hGrid.allPrimes).1 k)) *
              (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z) := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun q _ => by ring
        linarith
      have hgap_nnR : 0 ≤ (rosserExpectedGap (fun p => 1 / ((p : ℝ) - 1)) hGrid.allPrimes).1 k :=
        (rosserExpectedGap_nonneg hGrid.allPrimes fun r hr => by
          have h3 : (3 : ℝ) ≤ (r.1 : ℝ) := by exact_mod_cast (hGrid.hPrimes3 r hr).2
          exact ⟨div_nonneg zero_le_one (by linarith), by rw [div_lt_one (by linarith)]; linarith⟩).1 k
      have hmain_encl := mul_one_add_le_ceilDiv_scale hMass_nn (by linarith) hMassHi_nn hMass_le hgap_encl
      have hdel_encl :
          (((modeWeightMax c.mode * modeNormConst c.mode * ((c.bNum : ℝ) / (c.bDen : ℝ)) *
            (hGrid.foldBlockLen : ℝ) / hGrid.volReal) *
            Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)))) * ((primeBinSet N c.stepInv j).card : ℝ)) ≤
            (delHi : ℝ) / (SCALE : ℝ) :=
        SciHi.toScaleHi_mem
          (SciHi.mul_mem (by positivity) (Nat.cast_nonneg _) (hGrid.hFoldDelUnit hfold_ne) hBinCnt) hdel
      have hfc_nn := sciHi_val_nonneg_of_isWF hfc_wf
      have hfd_nn := sciHi_val_nonneg_of_isWF hfd_wf
      have hds_nn : 0 ≤ modeDegSlope c.mode c.stepInv := by
        unfold modeDegSlope modeLogSlope; cases c.mode <;> positivity
      have hds_mem := degSlope_mem c.mode hsi
      set qCoeff : ℤ :=
        if md = 2 then qBaseNoExtraOf box pPower true + c.extraHi
        else if md = 1 then qBaseNoExtraOf box pPower false + c.extraHi
        else ordCoeffAt grid c (pPower * j + k)
      have hqC_nnR : (0 : ℝ) ≤ (qCoeff : ℝ) / (SCALE : ℝ) :=
        div_nonneg (by exact_mod_cast hqC_nn) hS.le
      have hEn_mem :
          SciHi.MemUpper
            (if md = 0 then ((qCoeff : ℝ) / (SCALE : ℝ)) * fCountSci.val
             else ((qCoeff : ℝ) / (SCALE : ℝ)) * fCountSci.val +
                  modeDegSlope c.mode c.stepInv * fDegSci.val) energySci := by
        by_cases hm2 : md = 2
        · subst hm2
          simp only [energySci, qCoeff, beq_self_eq_true, ↓reduceIte, OfNat.ofNat_ne_zero]
          exact sciHi_add_mem (mul_nonneg hqC_nnR hfc_nn) (mul_nonneg hds_nn hfd_nn)
            (SciHi.mul_mem hqC_nnR hfc_nn (sciHi_ofScaled12_mem hqC_nnR le_rfl) (sciHi_self_mem_of_isWF hfc_wf))
            (SciHi.mul_mem hds_nn hfd_nn hds_mem (sciHi_self_mem_of_isWF hfd_wf))
        · by_cases hm1 : md = 1
          · subst hm1
            simp only [energySci, qCoeff, beq_self_eq_true, OfNat.one_ne_ofNat, beq_iff_eq,
              ↓reduceIte, one_ne_zero]
            exact sciHi_add_mem (mul_nonneg hqC_nnR hfc_nn) (mul_nonneg hds_nn hfd_nn)
              (SciHi.mul_mem hqC_nnR hfc_nn (sciHi_ofScaled12_mem hqC_nnR le_rfl) (sciHi_self_mem_of_isWF hfc_wf))
              (SciHi.mul_mem hds_nn hfd_nn hds_mem (sciHi_self_mem_of_isWF hfd_wf))
          · have hm0 : md = 0 := by lia
            subst hm0
            simp only [energySci, qCoeff, beq_iff_eq, OfNat.zero_ne_ofNat, zero_ne_one, ↓reduceIte]
            exact SciHi.mul_mem hqC_nnR hfc_nn (sciHi_ofScaled12_mem hqC_nnR le_rfl) (sciHi_self_mem_of_isWF hfc_wf)
      have hEn_nn : 0 ≤ (if md = 0 then ((qCoeff : ℝ) / (SCALE : ℝ)) * fCountSci.val
          else ((qCoeff : ℝ) / (SCALE : ℝ)) * fCountSci.val +
               modeDegSlope c.mode c.stepInv * fDegSci.val) := by
        split_ifs <;> positivity
      have hfee_encl :
          unitReal * (((primeBinSet N c.stepInv j).card : ℝ) *
            (if md = 0 then ((qCoeff : ℝ) / (SCALE : ℝ)) * fCountSci.val
             else ((qCoeff : ℝ) / (SCALE : ℝ)) * fCountSci.val +
                  modeDegSlope c.mode c.stepInv * fDegSci.val)) ≤ (fee : ℝ) / (SCALE : ℝ) :=
        SciHi.toScaleHi_mem
          (SciHi.mul_mem hunit_nn (mul_nonneg (Nat.cast_nonneg _) hEn_nn) hGrid.hUnit
            (SciHi.mul_mem (Nat.cast_nonneg _) hEn_nn hBinCnt hEn_mem)) hfee
      have hdel_term := del_term_div_XV_le c.mode (cardR := ((primeBinSet N c.stepInv j).card : ℝ))
        hN hv_pos hVN_pos hGrid.hVolLo hlo hhi
        (Nat.cast_nonneg _) hK_card (Nat.cast_nonneg _)
      have hdel_eq :
          ((modeWeightMax c.mode * modeNormConst c.mode * ((c.bNum : ℝ) / (c.bDen : ℝ)) / hGrid.volReal) *
            Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)))) *
            ((hGrid.foldBlockLen : ℝ) * ((primeBinSet N c.stepInv j).card : ℝ)) =
          ((modeWeightMax c.mode * modeNormConst c.mode * ((c.bNum : ℝ) / (c.bDen : ℝ)) *
            (hGrid.foldBlockLen : ℝ) / hGrid.volReal) *
            Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)))) * ((primeBinSet N c.stepInv j).card : ℝ) := by ring
      rw [hdel_eq] at hdel_term
      have hdel_mul := (div_le_iff₀ hXV_pos).mp (hdel_term.trans hdel_encl)
      have hrem_mul := (div_le_iff₀ hXV_pos).mp (hrem_fold.trans hfee_encl)
      have hmain_mul := mul_le_mul_of_nonneg_right hmain_encl hXV_pos.le
      push_cast
      rw [add_div, add_div, add_mul, add_mul]
      linarith

private theorem evalOrdinaryBin_pruned_sound
    {grids : SharedPrimeGrids} {grid : SharedPrimeGrid} {dpTab : DpRowTab} {c : FiniteCellCert}
    {N j pPower md treeIdx : ℕ} {box : PrimeBinData} {totNoExtraHi bHi : ℤ}
    (heven : Even N) (hN : 0 < N)
    (hsi : 0 < c.stepInv) (hvolPos : 0 < c.volumeLo)
    (hlo : (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ))
    (hhi : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ))
    (hj : c.zBin + 1 ≤ j) (hjHi : j ≤ max c.yBin (c.ordCap / 2)) (hpPow : pPower = 1 ∨ pPower = 2)
    (hgetBox : grid.bins.get j = some box)
    {rowIdx : ℕ} (hgetRow : dpTab.get rowIdx = some (.pruned md treeIdx totNoExtraHi))
    (hInCell : CellUsesRow c pPower j rowIdx)
    (hGrid : PrimeGridHyp grids grid dpTab c N)
    (hProg : ProgressionBoundHyp grids grid dpTab c N hGrid)
    (heval : evalOrdinaryBin grids grid c
      (match c.mode with
       | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 (193 * c.stepInv)).hi
       | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 (80 * c.stepInv)).hi)
      (match c.mode with
       | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 193).hi
       | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 80).hi)
      box j pPower (.pruned md treeIdx totNoExtraHi) = some bHi) :
    let Z := Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))
    (∑ q ∈ primeBinSet N c.stepInv j, sievedVonMangoldtDvd c.mode N Z (q ^ pPower)) ≤
      ((bHi : ℝ) / (SCALE : ℝ)) * (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z) := by
  intro Z
  have hS := SCALE_real_pos
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hVN_pos : 0 < sieveVolume N Z := sieveVolume_pos_of_even heven Z
  have hXV_pos : 0 < modeVolumeX c.mode (N : ℝ) * sieveVolume N Z :=
    mul_pos (modeVolumeX_pos c.mode hNR) hVN_pos
  have _ := hvolPos
  have hv_pos : (0 : ℝ) < hGrid.volReal := hGrid.hVolPos
  have hwm_pos : 0 < modeWeightMax c.mode := modeWeightMax_pos c.mode
  have hnc_pos : 0 < modeNormConst c.mode := modeNormConst_pos c.mode
  have hMass_le : (∑ q ∈ primeBinSet N c.stepInv j, (1 : ℝ) / (Nat.totient (q ^ pPower) : ℝ)) ≤
      ((if pPower == 1 then box.massHi else box.squareMassHi : ℤ) : ℝ) / (SCALE : ℝ) := by
    rcases hpPow with rfl | rfl
    · simpa using hGrid.hBinMass1 j box (by lia) hjHi hgetBox
    · simpa using hGrid.hBinMass2 j box (by lia) hjHi hgetBox
  have hMass_nn : 0 ≤ ∑ q ∈ primeBinSet N c.stepInv j, (1 : ℝ) / (Nat.totient (q ^ pPower) : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hMassHi_nn : 0 ≤ (if pPower == 1 then box.massHi else box.squareMassHi) := by
    have hle := hMass_nn.trans hMass_le
    have hmul := (div_nonneg_iff.mp hle).resolve_right (fun h => by linarith [h.2])
    exact_mod_cast hmul.1
  have hBinCnt := hGrid.hBinCount j box (by lia) hjHi hgetBox
  set unitReal : ℝ :=
    (modeNormConst c.mode / hGrid.volReal) *
      Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)) / 2)
  have hunit_nn : 0 ≤ unitReal := by
    dsimp [unitReal]; exact mul_nonneg (div_nonneg hnc_pos.le hv_pos.le) (Real.exp_pos _).le
  unfold evalOrdinaryBin at heval
  dsimp only at heval
  obtain ⟨_, heval⟩ := of_ite_none_eq_some heval
  obtain ⟨hocc_not_gt, heval⟩ := of_ite_none_eq_some heval
  have hocc_le : pPower * j ≤ c.ordCap := by
    simp only [not_lt] at hocc_not_gt; exact hocc_not_gt
  obtain ⟨h1, heval⟩ := of_ite_none_eq_some heval
  obtain ⟨h2, heval⟩ := of_ite_none_eq_some heval
  have ⟨hz6, hmd_le2⟩ : c.zBin ≤ 6 * c.stepInv ∧ md ≤ 2 := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at h1
    exact h1
  have hmd2_quad : md = 2 → c.mode = .quad := fun hm2 => by
    by_contra hnq; exact h2 (by simp [hm2, hnq])
  cases hgetTm : grids.treeMetaTab.get treeIdx with
  | none => rw [hgetTm] at heval; cases heval
  | some tm =>
    rw [hgetTm] at heval; dsimp only at heval
    obtain ⟨h3, heval⟩ := of_ite_none_eq_some heval
    obtain ⟨h4, heval⟩ := of_ite_none_eq_some heval
    have ⟨hwcap1, htmgap_nn⟩ : 1 ≤ tm.wCap ∧ 0 ≤ tm.gapHi := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, bltInt_eq, not_or, not_lt] at h3
      exact h3
    have ⟨habs_wf, hlogA_wf, hprim_wf, hlogP_wf⟩ :
        tm.absMass.isWF = true ∧ tm.logAbs.isWF = true ∧ tm.primMass.isWF = true ∧ tm.logPrim.isWF = true := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at h4
      exact ⟨h4.1.1.1, h4.1.1.2, h4.1.2, h4.2⟩
    set exCh : ℕ := if tm.numPrimes > 16 then tm.numPrimes - 16 else 0
    obtain ⟨delHi, hdel, heval⟩ := of_option_bind_eq_some heval
    obtain ⟨chHi, hch, heval⟩ := of_option_bind_eq_some heval
    obtain ⟨fee, hfee, heval⟩ := of_option_bind_eq_some heval
    injection heval with hb; subst hb
    set energySci : SciHi :=
      if md == 2 then
        ((SciHi.ofScaled12 (qBaseNoExtraOf box pPower true + c.extraHi + chHi)).mul tm.primMass).add
          ((match c.mode with
            | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 193).hi
            | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 80).hi).mul tm.logPrim)
      else if md == 1 then
        ((SciHi.ofScaled12 ((match c.mode with
          | .quad => qBaseNoExtraOf box pPower false + c.extraHi
          | .linear => linearOrdCoeffHi c.bNum c.bDen (pPower * j) c.stepInv) + chHi)).mul tm.absMass).add
          ((match c.mode with
            | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 193).hi
            | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 80).hi).mul tm.logAbs)
      else
        (SciHi.ofScaled12 ((totNoExtraHi + (match c.mode with | .quad => c.extraHi | .linear => 0)) + chHi)).mul tm.absMass
    have hnp_eq : tm.numPrimes = hGrid.allPrimes.length :=
      hGrid.hPrunedNumPrimes pPower j rowIdx md treeIdx totNoExtraHi tm hInCell hgetRow hgetTm
    set T := hGrid.treeOf treeIdx
    set ps := hGrid.treePrime
    obtain ⟨hTwf, hTwcap, hps3, hpsLe, hps_inj, hps_cov, hTgap⟩ :=
      hGrid.hTreeEntry treeIdx tm hgetTm hz6 hnp_eq
    obtain ⟨hbase_nn, hrem_tree⟩ := hProg.hPrunedUpper j box rowIdx treeIdx tm md totNoExtraHi
      pPower hj hpPow hocc_le hgetBox hgetRow hInCell hgetTm hz6 hmd_le2 hmd2_quad hnp_eq
    set K := treeCoprimeMod ps tm.numPrimes N
    have hK_ne : K ≠ 0 := treeCoprimeMod_ne_zero ps tm.numPrimes N hps3
    have hK_card : (K.primeFactors.card : ℝ) ≤ ((tm.wCap * tm.numPrimes : ℕ) : ℝ) := by
      have h1 : K.primeFactors.card ≤ tm.numPrimes := treeCoprimeMod_primeFactors_card_le ps tm.numPrimes N hps3
      have h2 : tm.numPrimes ≤ tm.wCap * tm.numPrimes := Nat.le_mul_of_pos_left tm.numPrimes hwcap1
      exact_mod_cast h1.trans h2
    have hsum_up :
        (∑ q ∈ primeBinSet N c.stepInv j, sievedVonMangoldtDvd c.mode N Z (q ^ pPower)) ≤
          ((primeBinSet N c.stepInv j).card : ℝ) *
            (modeWeightMax c.mode * Real.log (N : ℝ) * (K.primeFactors.card : ℝ)) +
          ((∑ q ∈ primeBinSet N c.stepInv j, (1 : ℝ) / (Nat.totient (q ^ pPower) : ℝ)) *
            (1 + OddStoppingTree.normalizedTreeGap (fun i => 1 / ((ps i : ℝ) - 1)) tm.numPrimes tm.numPrimes T)) *
            (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z) +
          ∑ q ∈ primeBinSet N c.stepInv j,
            |treeDivisorSum ps (fun d => if Nat.Coprime d N then progressionRemCoprime c.mode N K (q ^ pPower * d) else 0) T| := by
      have hper_q : ∀ q ∈ primeBinSet N c.stepInv j,
          sievedVonMangoldtDvd c.mode N Z (q ^ pPower) ≤
            modeWeightMax c.mode * Real.log (N : ℝ) * (K.primeFactors.card : ℝ) +
            (modeVolumeX c.mode (N : ℝ) / (Nat.totient (q ^ pPower) : ℝ)) * sieveVolume N Z *
              (1 + OddStoppingTree.normalizedTreeGap (fun i => 1 / ((ps i : ℝ) - 1)) tm.numPrimes tm.numPrimes T) +
            |treeDivisorSum ps (fun d => if Nat.Coprime d N then progressionRemCoprime c.mode N K (q ^ pPower * d) else 0) T| := by
        intro q hq
        have hq_cop : ∀ i < tm.numPrimes, Nat.Coprime (ps i) (q ^ pPower) := fun i hi =>
          coprime_bin_pow_of_gt_zBin hsi hj hq (hps3 i hi).1 (hpsLe i hi)
        exact pruned_tree_sieve_bound_coprime c.mode heven hN T hTwf hTwcap ps hps3 hps_inj hps_cov hq_cop hK_ne
      have hs := Finset.sum_le_sum hper_q
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hs
      have hrew :
          (∑ q ∈ primeBinSet N c.stepInv j,
            (modeVolumeX c.mode (N : ℝ) / (Nat.totient (q ^ pPower) : ℝ)) * sieveVolume N Z *
              (1 + OddStoppingTree.normalizedTreeGap (fun i => 1 / ((ps i : ℝ) - 1)) tm.numPrimes tm.numPrimes T)) =
          ((∑ q ∈ primeBinSet N c.stepInv j, (1 : ℝ) / (Nat.totient (q ^ pPower) : ℝ)) *
            (1 + OddStoppingTree.normalizedTreeGap (fun i => 1 / ((ps i : ℝ) - 1)) tm.numPrimes tm.numPrimes T)) *
            (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z) := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ => by ring
      linarith
    have hTgap_nn : 0 ≤ OddStoppingTree.normalizedTreeGap
        (fun i => 1 / ((ps i : ℝ) - 1)) tm.numPrimes tm.numPrimes T :=
      (OddStoppingTree.normalizedTreeGap_mono
        (g₁ := fun i => 1 / ((ps i : ℝ) - 1)) (g₂ := fun i => 1 / ((ps i : ℝ) - 1))
        (fun i hi => by
          have h3 : (3 : ℝ) ≤ (ps i : ℝ) := by exact_mod_cast (hps3 i hi).2
          exact ⟨div_nonneg zero_le_one (by linarith), le_rfl, by rw [div_lt_one (by linarith)]; linarith⟩)
        T tm.numPrimes le_rfl hTwf).1
    have hmain_encl := mul_one_add_le_ceilDiv_scale hMass_nn (by linarith) hMassHi_nn hMass_le hTgap
    have hdel_unit_nn :
        0 ≤ (modeWeightMax c.mode * modeNormConst c.mode * ((c.bNum : ℝ) / (c.bDen : ℝ)) /
          hGrid.volReal) * Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ))) :=
      mul_nonneg
        (div_nonneg
          (mul_nonneg (mul_nonneg hwm_pos.le hnc_pos.le)
            (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
          hv_pos.le)
        (Real.exp_pos _).le
    have hdel_encl :
        (((modeWeightMax c.mode * modeNormConst c.mode * ((c.bNum : ℝ) / (c.bDen : ℝ)) /
          hGrid.volReal) *
          Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)))) *
          (((tm.wCap * tm.numPrimes : ℕ) : ℝ) * ((primeBinSet N c.stepInv j).card : ℝ))) ≤
          (delHi : ℝ) / (SCALE : ℝ) :=
      SciHi.toScaleHi_mem
        (SciHi.mul_mem hdel_unit_nn
          (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hGrid.hTreeDelUnit
          (SciHi.mul_mem (Nat.cast_nonneg _) (Nat.cast_nonneg _)
            (sciHi_ofNat_mem (tm.wCap * tm.numPrimes)) hBinCnt)) hdel
    have hch_unit_nn :
        0 ≤ modeWeightMax c.mode * ((c.bNum : ℝ) / (c.bDen : ℝ)) *
          Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)) / 2) :=
      mul_nonneg
        (mul_nonneg hwm_pos.le (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
        (Real.exp_pos _).le
    set chReal : ℝ :=
      (modeWeightMax c.mode * ((c.bNum : ℝ) / (c.bDen : ℝ)) *
        Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)) / 2)) * ((tm.wCap * exCh : ℕ) : ℝ)
    have hch_nn : 0 ≤ chReal := mul_nonneg hch_unit_nn (Nat.cast_nonneg _)
    have hch_encl : chReal ≤ (chHi : ℝ) / (SCALE : ℝ) :=
      SciHi.toScaleHi_mem
        (SciHi.mul_mem hch_unit_nn (Nat.cast_nonneg _) hGrid.hTreeChainUnit
          (sciHi_ofNat_mem (tm.wCap * exCh))) hch
    set baseCoeff : ℤ :=
      if md = 2 then qBaseNoExtraOf box pPower true + c.extraHi
      else if md = 1 then
        match c.mode with
        | .quad => qBaseNoExtraOf box pPower false + c.extraHi
        | .linear => linearOrdCoeffHi c.bNum c.bDen (pPower * j) c.stepInv
      else totNoExtraHi + (match c.mode with | .quad => c.extraHi | .linear => 0)
    have hbase_nnR : (0 : ℝ) ≤ (baseCoeff : ℝ) / (SCALE : ℝ) :=
      div_nonneg (by exact_mod_cast hbase_nn) hS.le
    have hbc_mem : SciHi.MemUpper ((baseCoeff : ℝ) / (SCALE : ℝ) + chReal)
        (SciHi.ofScaled12 (baseCoeff + chHi)) := by
      apply sciHi_ofScaled12_mem (add_nonneg hbase_nnR hch_nn)
      push_cast; rw [add_div]; exact add_le_add le_rfl hch_encl
    have habs_nn := sciHi_val_nonneg_of_isWF habs_wf
    have hlogA_nn := sciHi_val_nonneg_of_isWF hlogA_wf
    have hprim_nn := sciHi_val_nonneg_of_isWF hprim_wf
    have hlogP_nn := sciHi_val_nonneg_of_isWF hlogP_wf
    have hls_nn : 0 ≤ modeLogSlope c.mode := by unfold modeLogSlope; cases c.mode <;> norm_num
    have hls_mem := logSlope_mem c.mode
    set enReal : ℝ :=
      if md = 2 then
        (((baseCoeff : ℝ) / (SCALE : ℝ) + chReal) * tm.primMass.val +
          modeLogSlope c.mode * tm.logPrim.val)
      else if md = 1 then
        (((baseCoeff : ℝ) / (SCALE : ℝ) + chReal) * tm.absMass.val +
          modeLogSlope c.mode * tm.logAbs.val)
      else
        (((baseCoeff : ℝ) / (SCALE : ℝ) + chReal) * tm.absMass.val)
    have hEn_nn : 0 ≤ enReal := by
      dsimp [enReal]
      split_ifs
      · exact add_nonneg (mul_nonneg (add_nonneg hbase_nnR hch_nn) hprim_nn) (mul_nonneg hls_nn hlogP_nn)
      · exact add_nonneg (mul_nonneg (add_nonneg hbase_nnR hch_nn) habs_nn) (mul_nonneg hls_nn hlogA_nn)
      · exact mul_nonneg (add_nonneg hbase_nnR hch_nn) habs_nn
    have hEn_mem : SciHi.MemUpper enReal energySci := by
      by_cases hm2 : md = 2
      · subst hm2
        simp only [enReal, energySci, baseCoeff, beq_self_eq_true, ↓reduceIte] at hbc_mem ⊢
        exact sciHi_add_mem (mul_nonneg (add_nonneg hbase_nnR hch_nn) hprim_nn)
          (mul_nonneg hls_nn hlogP_nn)
          (SciHi.mul_mem (add_nonneg hbase_nnR hch_nn) hprim_nn hbc_mem (sciHi_self_mem_of_isWF hprim_wf))
          (SciHi.mul_mem hls_nn hlogP_nn hls_mem (sciHi_self_mem_of_isWF hlogP_wf))
      · by_cases hm1 : md = 1
        · subst hm1
          simp only [enReal, energySci, baseCoeff, beq_self_eq_true, OfNat.one_ne_ofNat,
            beq_iff_eq, ↓reduceIte] at hbc_mem ⊢
          exact sciHi_add_mem (mul_nonneg (add_nonneg hbase_nnR hch_nn) habs_nn)
            (mul_nonneg hls_nn hlogA_nn)
            (SciHi.mul_mem (add_nonneg hbase_nnR hch_nn) habs_nn hbc_mem (sciHi_self_mem_of_isWF habs_wf))
            (SciHi.mul_mem hls_nn hlogA_nn hls_mem (sciHi_self_mem_of_isWF hlogA_wf))
        · have hm0 : md = 0 := by lia
          subst hm0
          simp only [enReal, energySci, baseCoeff, beq_iff_eq, OfNat.zero_ne_ofNat,
            zero_ne_one, ↓reduceIte] at hbc_mem ⊢
          exact SciHi.mul_mem (add_nonneg hbase_nnR hch_nn) habs_nn hbc_mem (sciHi_self_mem_of_isWF habs_wf)
    have hfee' : (c.unitSci.mul (box.countSci.mul energySci)).toScaleHi = some fee := by
      cases hm : c.mode <;> simpa [energySci, hm] using hfee
    have hfee_encl :
        unitReal * (((primeBinSet N c.stepInv j).card : ℝ) * enReal) ≤ (fee : ℝ) / (SCALE : ℝ) :=
      SciHi.toScaleHi_mem
        (SciHi.mul_mem hunit_nn (mul_nonneg (Nat.cast_nonneg _) hEn_nn) hGrid.hUnit
          (SciHi.mul_mem (Nat.cast_nonneg _) hEn_nn hBinCnt hEn_mem)) hfee'
    have hdel_term := del_term_div_XV_le c.mode (cardR := ((primeBinSet N c.stepInv j).card : ℝ))
      hN hv_pos hVN_pos hGrid.hVolLo hlo hhi
      (Nat.cast_nonneg _) hK_card (Nat.cast_nonneg _)
    have hdel_mul := (div_le_iff₀ hXV_pos).mp (hdel_term.trans hdel_encl)
    have hrem_mul := (div_le_iff₀ hXV_pos).mp (hrem_tree.trans hfee_encl)
    have hmain_mul := mul_le_mul_of_nonneg_right hmain_encl hXV_pos.le
    push_cast
    rw [add_div, add_div, add_mul, add_mul]
    linarith

/-- **Soundness of `CertTypes.evalOrdinaryBin`** across ALL THREE `OrdDpRow` constructors
    (`.plain`, `.folded`, `.pruned`) and ALL sub-modes (`0, 1, 2`) for BOTH `WeightMode.quad`
    and `WeightMode.linear`! -/
theorem evalOrdinaryBin_sound
    {grids : SharedPrimeGrids} {grid : SharedPrimeGrid} {dpTab : DpRowTab} {c : FiniteCellCert}
    {N j rowIdx pPower : ℕ} {box : PrimeBinData} {row : OrdDpRow} {bHi : ℤ}
    (heven : Even N) (hN : 0 < N)
    (hsi : 0 < c.stepInv) (_haDen : 0 < c.aDen) (_hbDen : 0 < c.bDen)
    (hvolPos : 0 < c.volumeLo) (hlo : (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ))
    (hhi : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ))
    (hj : c.zBin + 1 ≤ j) (hjHi : j ≤ max c.yBin (c.ordCap / 2)) (hpPow : pPower = 1 ∨ pPower = 2)
    (hgetBox : grid.bins.get j = some box) (hgetRow : dpTab.get rowIdx = some row)
    (hInCell : CellUsesRow c pPower j rowIdx)
    (hGrid : PrimeGridHyp grids grid dpTab c N)
    (hProg : ProgressionBoundHyp grids grid dpTab c N hGrid)
    (heval : evalOrdinaryBin grids grid c
      (match c.mode with
       | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 (193 * c.stepInv)).hi
       | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 (80 * c.stepInv)).hi)
      (match c.mode with
       | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 193).hi
       | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 80).hi)
      box j pPower row = some bHi) :
    let Z := Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))
    (∑ q ∈ primeBinSet N c.stepInv j, sievedVonMangoldtDvd c.mode N Z (q ^ pPower)) ≤
      ((bHi : ℝ) / (SCALE : ℝ)) * (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z) := by
  cases row with
  | plain dpId k gapHi countSci =>
    exact evalOrdinaryBin_plain_sound heven hN hsi hvolPos hlo hj hjHi hpPow hgetBox hgetRow hGrid hProg heval
  | folded dpId k md gapHi fCountSci fDegSci =>
    exact evalOrdinaryBin_folded_sound heven hN hsi hvolPos hlo hhi hj hjHi hpPow hgetBox hgetRow hGrid hProg heval
  | pruned md treeIdx totNoExtraHi =>
    exact evalOrdinaryBin_pruned_sound heven hN hsi hvolPos hlo hhi hj hjHi hpPow hgetBox hgetRow hInCell hGrid hProg heval

/-- Soundness of `CertTypes.evalRunLoop` across a contiguous run of `remLen` bins. -/
theorem evalRunLoop_sound
    {grids : SharedPrimeGrids} {grid : SharedPrimeGrid} {dpTab : DpRowTab} {c : FiniteCellCert}
    {N pPower : ℕ} (heven : Even N) (hN : 0 < N)
    (hsi : 0 < c.stepInv) (haDen : 0 < c.aDen) (hbDen : 0 < c.bDen)
    (hvolPos : 0 < c.volumeLo) (hlo : (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ))
    (hhi : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ))
    (hpPow : pPower = 1 ∨ pPower = 2)
    (hGrid : PrimeGridHyp grids grid dpTab c N)
    (hProg : ProgressionBoundHyp grids grid dpTab c N hGrid) :
    ∀ (remLen j rowIdx step : ℕ) (acc : ℤ) (jEnd : ℕ) (accEnd : ℤ),
      c.zBin + 1 ≤ j →
      jEnd ≤ max c.yBin (c.ordCap / 2) + 1 →
      (∀ j' rowIdx', InRunLoop remLen j rowIdx step j' rowIdx' → CellUsesRow c pPower j' rowIdx') →
      evalRunLoop grids grid dpTab c
        (match c.mode with
         | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 (193 * c.stepInv)).hi
         | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 (80 * c.stepInv)).hi)
        (match c.mode with
         | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 193).hi
         | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 80).hi)
        pPower remLen j rowIdx step acc = some (jEnd, accEnd) →
      jEnd = j + remLen ∧
      (∑ k ∈ Finset.Ico j jEnd, ∑ q ∈ primeBinSet N c.stepInv k,
        sievedVonMangoldtDvd c.mode N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))) (q ^ pPower)) ≤
        (((accEnd - acc : ℤ) : ℝ) / (SCALE : ℝ)) *
          (modeVolumeX c.mode (N : ℝ) * sieveVolume N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ)))) := by
  intro remLen
  induction remLen with
  | zero =>
    intro j rowIdx step acc jEnd accEnd _ _ _ heval
    simp only [evalRunLoop, Option.some.injEq, Prod.mk.injEq] at heval
    rcases heval with ⟨rfl, rfl⟩
    simp
  | succ r ih =>
    intro j rowIdx step acc jEnd accEnd hj hjEndHi hInCell heval
    set degS : SciHi := match c.mode with
      | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 (193 * c.stepInv)).hi
      | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 (80 * c.stepInv)).hi
    set logS : SciHi := match c.mode with
      | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 193).hi
      | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 80).hi
    simp only [evalRunLoop] at heval
    cases hgetB : grid.bins.get j with
    | none => simp [hgetB] at heval
    | some box =>
      cases hgetR : dpTab.get rowIdx with
      | none => simp [hgetB, hgetR] at heval
      | some row =>
        simp only [hgetB, hgetR] at heval
        cases hb : evalOrdinaryBin grids grid c degS logS box j pPower row with
        | none => simp [hb] at heval
        | some bHi =>
          simp only [hb] at heval
          have hInRest : ∀ j' rowIdx', InRunLoop r (j + 1) (rowIdx + step) step j' rowIdx' →
              CellUsesRow c pPower j' rowIdx' := fun j' rowIdx' ⟨t, ht, hj', hr'⟩ =>
            hInCell j' rowIdx' ⟨t + 1, by lia, by lia, by rw [hr', Nat.add_mul, Nat.one_mul]; lia⟩
          obtain ⟨heq_rest, hrest⟩ := ih (j + 1) (rowIdx + step) step (acc + bHi) jEnd accEnd
            (by lia) hjEndHi hInRest heval
          have hIn0 : CellUsesRow c pPower j rowIdx :=
            hInCell j rowIdx ⟨0, by lia, by simp, by simp⟩
          have hjHi : j ≤ max c.yBin (c.ordCap / 2) := by lia
          have h1 := evalOrdinaryBin_sound heven hN hsi haDen hbDen hvolPos hlo hhi hj hjHi hpPow
            hgetB hgetR hIn0 hGrid hProg hb
          refine ⟨by lia, ?_⟩
          have hIco : Finset.Ico j jEnd = insert j (Finset.Ico (j + 1) jEnd) := by
            ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; lia
          rw [hIco, Finset.sum_insert (by simp)]
          have hcast : ((bHi : ℝ) / (SCALE : ℝ)) + (((accEnd - (acc + bHi) : ℤ) : ℝ) / (SCALE : ℝ)) =
              (((accEnd - acc : ℤ) : ℝ) / (SCALE : ℝ)) := by
            push_cast; ring
          set Z := Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))
          set XV := modeVolumeX c.mode (N : ℝ) * sieveVolume N Z
          calc
            (∑ q ∈ primeBinSet N c.stepInv j, sievedVonMangoldtDvd c.mode N Z (q ^ pPower)) +
                (∑ k ∈ Finset.Ico (j + 1) jEnd, ∑ q ∈ primeBinSet N c.stepInv k,
                  sievedVonMangoldtDvd c.mode N Z (q ^ pPower))
                ≤ ((bHi : ℝ) / (SCALE : ℝ)) * XV + (((accEnd - (acc + bHi) : ℤ) : ℝ) / (SCALE : ℝ)) * XV :=
                  add_le_add h1 hrest
            _ = (((bHi : ℝ) / (SCALE : ℝ)) + (((accEnd - (acc + bHi) : ℤ) : ℝ) / (SCALE : ℝ))) * XV := by ring
            _ = (((accEnd - acc : ℤ) : ℝ) / (SCALE : ℝ)) * XV := by rw [hcast]

/-- Soundness of `CertTypes.evalTokenList` across packed RLE tokens. -/
theorem evalTokenList_sound
    {grids : SharedPrimeGrids} {grid : SharedPrimeGrid} {dpTab : DpRowTab} {c : FiniteCellCert}
    {N pPower : ℕ} (heven : Even N) (hN : 0 < N)
    (hsi : 0 < c.stepInv) (haDen : 0 < c.aDen) (hbDen : 0 < c.bDen)
    (hvolPos : 0 < c.volumeLo) (hlo : (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ))
    (hhi : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ))
    (hpPow : pPower = 1 ∨ pPower = 2)
    (hGrid : PrimeGridHyp grids grid dpTab c N)
    (hProg : ProgressionBoundHyp grids grid dpTab c N hGrid) :
    ∀ (toks : List ℕ) (j : ℕ) (acc : ℤ) (jEnd : ℕ) (accEnd : ℤ),
      c.zBin + 1 ≤ j →
      jEnd ≤ max c.yBin (c.ordCap / 2) + 1 →
      (∀ j' rowIdx', InTokenList j toks j' rowIdx' → CellUsesRow c pPower j' rowIdx') →
      evalTokenList grids grid dpTab c
        (match c.mode with
         | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 (193 * c.stepInv)).hi
         | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 (80 * c.stepInv)).hi)
        (match c.mode with
         | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 193).hi
         | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 80).hi)
        pPower j acc toks = some (jEnd, accEnd) →
      jEnd = j + tokenListLen toks ∧
      (∑ k ∈ Finset.Ico j jEnd, ∑ q ∈ primeBinSet N c.stepInv k,
        sievedVonMangoldtDvd c.mode N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))) (q ^ pPower)) ≤
        (((accEnd - acc : ℤ) : ℝ) / (SCALE : ℝ)) *
          (modeVolumeX c.mode (N : ℝ) * sieveVolume N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ)))) := by
  have evalRunLoop_end : ∀ (remLen j rowIdx step : ℕ) (acc : ℤ) (jEnd : ℕ) (accEnd : ℤ)
      (degS logS : SciHi),
      evalRunLoop grids grid dpTab c degS logS pPower remLen j rowIdx step acc = some (jEnd, accEnd) →
      jEnd = j + remLen := by
    intro remLen; induction remLen with
    | zero => intro _ _ _ _ _ _ _ _ h; simp [evalRunLoop] at h; lia
    | succ r ih =>
      intro j rowIdx step acc jEnd accEnd degS logS h
      simp only [evalRunLoop] at h
      cases hB : grid.bins.get j with
      | none => simp [hB] at h
      | some box =>
        cases hR : dpTab.get rowIdx with
        | none => simp [hB, hR] at h
        | some row =>
          simp only [hB, hR] at h
          cases hE : evalOrdinaryBin grids grid c degS logS box j pPower row with
          | none => simp [hE] at h
          | some bHi =>
            simp only [hE] at h
            have := ih (j + 1) (rowIdx + step) step (acc + bHi) jEnd accEnd degS logS h
            lia
  intro toks
  induction toks with
  | nil =>
    intro j acc jEnd accEnd _ _ _ heval
    simp only [evalTokenList, Option.some.injEq, Prod.mk.injEq] at heval
    rcases heval with ⟨rfl, rfl⟩
    simp [tokenListLen]
  | cons tok rest ih =>
    intro j acc jEnd accEnd hj hjEndHi hInCell heval
    set degS : SciHi := match c.mode with
      | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 (193 * c.stepInv)).hi
      | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 (80 * c.stepInv)).hi
    set logS : SciHi := match c.mode with
      | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 193).hi
      | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 80).hi
    simp only [evalTokenList] at heval
    split_ifs at heval with hbad
    cases hrun : evalRunLoop grids grid dpTab c degS logS pPower (tok % 512) j (tok / 512 / 2) (tok / 512 % 2) acc with
    | none => simp [hrun] at heval
    | some pair =>
      rcases pair with ⟨jNext, accNext⟩
      simp only [hrun] at heval
      have hjNext_eq : jNext = j + tok % 512 :=
        evalRunLoop_end (tok % 512) j (tok / 512 / 2) (tok / 512 % 2) acc jNext accNext degS logS hrun
      have hIn2 : ∀ j' rowIdx', InTokenList jNext rest j' rowIdx' → CellUsesRow c pPower j' rowIdx' :=
        fun j' rowIdx' h => hInCell j' rowIdx' (Or.inr (hjNext_eq ▸ h))
      obtain ⟨h2_eq, h2_sum⟩ := ih jNext accNext jEnd accEnd (by lia) hjEndHi hIn2 heval
      have h1_le : j ≤ jNext := by lia
      have h2_le : jNext ≤ jEnd := by lia
      have hjNextHi : jNext ≤ max c.yBin (c.ordCap / 2) + 1 := by lia
      have hIn1 : ∀ j' rowIdx', InRunLoop (tok % 512) j (tok / 512 / 2) (tok / 512 % 2) j' rowIdx' →
          CellUsesRow c pPower j' rowIdx' := fun j' rowIdx' h => hInCell j' rowIdx' (Or.inl h)
      obtain ⟨_, h1_sum⟩ := evalRunLoop_sound heven hN hsi haDen hbDen hvolPos hlo hhi hpPow
        hGrid hProg (tok % 512) j (tok / 512 / 2) (tok / 512 % 2) acc jNext accNext hj hjNextHi hIn1 hrun
      refine ⟨by simp only [tokenListLen]; lia, ?_⟩
      rw [← Finset.sum_Ico_consecutive _ h1_le h2_le]
      have hcast : (((accNext - acc : ℤ) : ℝ) / (SCALE : ℝ)) + (((accEnd - accNext : ℤ) : ℝ) / (SCALE : ℝ)) =
          (((accEnd - acc : ℤ) : ℝ) / (SCALE : ℝ)) := by
        push_cast; ring
      set Z := Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))
      set XV := modeVolumeX c.mode (N : ℝ) * sieveVolume N Z
      calc
        (∑ k ∈ Finset.Ico j jNext, ∑ q ∈ primeBinSet N c.stepInv k,
            sievedVonMangoldtDvd c.mode N Z (q ^ pPower)) +
          (∑ k ∈ Finset.Ico jNext jEnd, ∑ q ∈ primeBinSet N c.stepInv k,
            sievedVonMangoldtDvd c.mode N Z (q ^ pPower))
            ≤ (((accNext - acc : ℤ) : ℝ) / (SCALE : ℝ)) * XV +
              (((accEnd - accNext : ℤ) : ℝ) / (SCALE : ℝ)) * XV := add_le_add h1_sum h2_sum
        _ = ((((accNext - acc : ℤ) : ℝ) / (SCALE : ℝ)) + (((accEnd - accNext : ℤ) : ℝ) / (SCALE : ℝ))) * XV := by ring
        _ = (((accEnd - acc : ℤ) : ℝ) / (SCALE : ℝ)) * XV := by rw [hcast]

/-- **Soundness of `CertTypes.checkWitRunTree`** across balanced RLE witness trees. -/
theorem checkWitRunTree_sound
    {grids : SharedPrimeGrids} {grid : SharedPrimeGrid} {dpTab : DpRowTab} {c : FiniteCellCert}
    {N pPower : ℕ} (heven : Even N) (hN : 0 < N)
    (hsi : 0 < c.stepInv) (haDen : 0 < c.aDen) (hbDen : 0 < c.bDen)
    (hvolPos : 0 < c.volumeLo) (hlo : (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ))
    (hhi : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ))
    (hpPow : pPower = 1 ∨ pPower = 2)
    (hGrid : PrimeGridHyp grids grid dpTab c N)
    (hProg : ProgressionBoundHyp grids grid dpTab c N hGrid) :
    ∀ (t : WitRunTree) (j jEnd : ℕ) (totSum : ℤ),
      c.zBin + 1 ≤ j →
      jEnd ≤ max c.yBin (c.ordCap / 2) + 1 →
      (∀ j' rowIdx', InWitRunTree j t j' rowIdx' → CellUsesRow c pPower j' rowIdx') →
      checkWitRunTree grids grid dpTab c
        (match c.mode with
         | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 (193 * c.stepInv)).hi
         | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 (80 * c.stepInv)).hi)
        (match c.mode with
         | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 193).hi
         | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 80).hi)
        pPower j t = some (jEnd, totSum) →
      jEnd = j + witRunTreeLen t ∧
      (∑ k ∈ Finset.Ico j jEnd, ∑ q ∈ primeBinSet N c.stepInv k,
        sievedVonMangoldtDvd c.mode N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))) (q ^ pPower)) ≤
        ((totSum : ℝ) / (SCALE : ℝ)) *
          (modeVolumeX c.mode (N : ℝ) * sieveVolume N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ)))) := by
  have evalRunLoop_end : ∀ (remLen j rowIdx step : ℕ) (acc : ℤ) (jEnd : ℕ) (accEnd : ℤ)
      (degS logS : SciHi),
      evalRunLoop grids grid dpTab c degS logS pPower remLen j rowIdx step acc = some (jEnd, accEnd) →
      jEnd = j + remLen := by
    intro remLen; induction remLen with
    | zero => intro _ _ _ _ _ _ _ _ h; simp [evalRunLoop] at h; lia
    | succ r ih =>
      intro j rowIdx step acc jEnd accEnd degS logS h
      simp only [evalRunLoop] at h
      cases hB : grid.bins.get j with
      | none => simp [hB] at h
      | some box =>
        cases hR : dpTab.get rowIdx with
        | none => simp [hB, hR] at h
        | some row =>
          simp only [hB, hR] at h
          cases hE : evalOrdinaryBin grids grid c degS logS box j pPower row with
          | none => simp [hE] at h
          | some bHi =>
            simp only [hE] at h
            have := ih (j + 1) (rowIdx + step) step (acc + bHi) jEnd accEnd degS logS h
            lia
  have evalTokenList_end : ∀ (toks : List ℕ) (j : ℕ) (acc : ℤ) (jEnd : ℕ) (accEnd : ℤ)
      (degS logS : SciHi),
      evalTokenList grids grid dpTab c degS logS pPower j acc toks = some (jEnd, accEnd) →
      jEnd = j + tokenListLen toks := by
    intro toks; induction toks with
    | nil => intro _ _ _ _ _ _ h; simp [evalTokenList] at h; simp [tokenListLen]; lia
    | cons tok rest ih =>
      intro j acc jEnd accEnd degS logS h
      simp only [evalTokenList] at h
      split_ifs at h with hbad
      cases hrun : evalRunLoop grids grid dpTab c degS logS pPower (tok % 512) j (tok / 512 / 2) (tok / 512 % 2) acc with
      | none => simp [hrun] at h
      | some pair =>
        rcases pair with ⟨jNext, accNext⟩
        simp only [hrun] at h
        have h1 := evalRunLoop_end _ _ _ _ _ _ _ _ _ hrun
        have h2 := ih jNext accNext jEnd accEnd degS logS h
        simp only [tokenListLen]; lia
  have checkWitRunTree_end : ∀ (t : WitRunTree) (j jEnd : ℕ) (totSum : ℤ) (degS logS : SciHi),
      checkWitRunTree grids grid dpTab c degS logS pPower j t = some (jEnd, totSum) →
      jEnd = j + witRunTreeLen t := by
    intro t; induction t with
    | empty => intro _ _ _ _ _ h; simp [checkWitRunTree] at h; simp [witRunTreeLen]; lia
    | leaf toks => intro j jEnd totSum degS logS h; exact evalTokenList_end toks j 0 jEnd totSum degS logS h
    | branch l r ihl ihr =>
      intro j jEnd totSum degS logS h
      simp only [checkWitRunTree] at h
      cases hl : checkWitRunTree grids grid dpTab c degS logS pPower j l with
      | none => simp [hl] at h
      | some pL =>
        rcases pL with ⟨jMid, sumL⟩
        simp only [hl] at h
        cases hr : checkWitRunTree grids grid dpTab c degS logS pPower jMid r with
        | none => simp [hr] at h
        | some pR =>
          rcases pR with ⟨jR, sumR⟩
          simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have h1 := ihl j jMid sumL degS logS hl
          have h2 := ihr jMid jR sumR degS logS hr
          simp only [witRunTreeLen]; lia
  intro t
  induction t with
  | empty =>
    intro j jEnd totSum _ _ _ heval
    simp only [checkWitRunTree, Option.some.injEq, Prod.mk.injEq] at heval
    rcases heval with ⟨rfl, rfl⟩
    simp [witRunTreeLen]
  | leaf toks =>
    intro j jEnd totSum hj hjEndHi hInCell heval
    simp only [checkWitRunTree] at heval
    simpa only [sub_zero, witRunTreeLen] using
      evalTokenList_sound heven hN hsi haDen hbDen hvolPos hlo hhi hpPow hGrid hProg toks j 0 jEnd totSum
        hj hjEndHi hInCell heval
  | branch l r ihl ihr =>
    intro j jEnd totSum hj hjEndHi hInCell heval
    set degS : SciHi := match c.mode with
      | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 (193 * c.stepInv)).hi
      | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 (80 * c.stepInv)).hi
    set logS : SciHi := match c.mode with
      | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 193).hi
      | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 80).hi
    simp only [checkWitRunTree] at heval
    cases hl : checkWitRunTree grids grid dpTab c degS logS pPower j l with
    | none => simp [hl] at heval
    | some pairL =>
      rcases pairL with ⟨jMid, sumL⟩
      simp only [hl] at heval
      cases hr : checkWitRunTree grids grid dpTab c degS logS pPower jMid r with
      | none => simp [hr] at heval
      | some pairR =>
        rcases pairR with ⟨jEndR, sumR⟩
        simp only [hr, Option.some.injEq, Prod.mk.injEq] at heval
        rcases heval with ⟨rfl, rfl⟩
        have hjMid_eq : jMid = j + witRunTreeLen l := checkWitRunTree_end l j jMid sumL degS logS hl
        have hjR_eq : jEndR = jMid + witRunTreeLen r := checkWitRunTree_end r jMid jEndR sumR degS logS hr
        have h1_le : j ≤ jMid := by lia
        have h2_le : jMid ≤ jEndR := by lia
        have hjMidHi : jMid ≤ max c.yBin (c.ordCap / 2) + 1 := by lia
        have hInL : ∀ j' rowIdx', InWitRunTree j l j' rowIdx' → CellUsesRow c pPower j' rowIdx' :=
          fun j' rowIdx' h => hInCell j' rowIdx' (Or.inl h)
        have hInR : ∀ j' rowIdx', InWitRunTree jMid r j' rowIdx' → CellUsesRow c pPower j' rowIdx' :=
          fun j' rowIdx' h => hInCell j' rowIdx' (Or.inr (hjMid_eq ▸ h))
        obtain ⟨_, h1_sum⟩ := ihl j jMid sumL hj hjMidHi hInL hl
        obtain ⟨_, h2_sum⟩ := ihr jMid jEndR sumR (hj.trans h1_le) hjEndHi hInR hr
        refine ⟨by simp only [witRunTreeLen]; lia, ?_⟩
        rw [← Finset.sum_Ico_consecutive _ h1_le h2_le]
        push_cast
        rw [add_div, add_mul]
        exact add_le_add h1_sum h2_sum

/-- **Lower-Bound Rosser Soundness (`lowerLo_sound`)** across all 3 `c.lowerMode ∈ {0, 1, 2}`. -/
theorem lowerLo_sound
    {grids : SharedPrimeGrids} {grid : SharedPrimeGrid} {dpTab : DpRowTab} {c : FiniteCellCert}
    {N : ℕ} {lowerCharge : ℤ}
    (heven : Even N) (hN : 0 < N)
    (hsi : 0 < c.stepInv) (hvolPos : 0 < c.volumeLo) (hcap : c.zBin ≤ c.lowerCap)
    (hextra_nn : 0 ≤ c.extraHi)
    (hlfc_wf : c.lowerFoldCntSci.isWF = true) (hlfd_wf : c.lowerFoldDegSci.isWF = true)
    (hlo : (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ))
    (hGrid : PrimeGridHyp grids grid dpTab c N)
    (hProg : ProgressionBoundHyp grids grid dpTab c N hGrid)
    (hchg :
      (if c.lowerMode == 0 then
        let coeffSci := SciHi.ofScaled12 (ordCoeffAt grid c c.lowerCap)
        (c.unitSci.mul (coeffSci.mul c.lowerCountSci)).toScaleHi
      else if c.lowerMode == 1 then
        let coeffSci := SciHi.ofScaled12 (ordCoeffAt grid c c.lowerCap)
        (c.unitSci.mul (coeffSci.mul c.lowerFoldCntSci)).toScaleHi
      else if c.lowerMode == 2 && c.mode == .quad then
        let bc := SciHi.ofScaled12 ((GridI.ofRatParts 3 5).hi + c.extraHi)
        let dc := SciHi.ofScaled12 (GridI.ofRatParts 50 (193 * c.stepInv)).hi
        (c.unitSci.mul ((bc.mul c.lowerFoldCntSci).add (dc.mul c.lowerFoldDegSci))).toScaleHi
      else none) = some lowerCharge) :
    let Z := Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))
    (((SCALE - c.lowerGapHi - lowerCharge : ℤ) : ℝ) / (SCALE : ℝ)) *
      (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z) ≤ sievedVonMangoldt c.mode N Z := by
  intro Z
  have hS := SCALE_real_pos
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hVN_pos : 0 < sieveVolume N Z := sieveVolume_pos_of_even heven Z
  have hXV_pos : 0 < modeVolumeX c.mode (N : ℝ) * sieveVolume N Z :=
    mul_pos (modeVolumeX_pos c.mode hNR) hVN_pos
  have _ := hvolPos
  have hv_pos : (0 : ℝ) < hGrid.volReal := hGrid.hVolPos
  set primesN := hGrid.allPrimes.filter (fun q => decide (¬ q.1 ∣ N))
  have hbase_plain := rosser_lower_sieve_bound c.mode heven hGrid.hSorted hGrid.hPrimes3 hGrid.hNodup
    hGrid.hCover (hGrid.hMaxCost.trans hcap)
  have hbase_cop := rosser_lower_sieve_bound_coprime c.mode heven hGrid.hSorted hGrid.hPrimes3 hGrid.hNodup
    hGrid.hCover (hGrid.hMaxCost.trans hcap) hGrid.foldCoprimeMod
  set unitReal : ℝ :=
    (modeNormConst c.mode / hGrid.volReal) *
      Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)) / 2)
  have hunit_nn : 0 ≤ unitReal :=
    mul_nonneg (div_nonneg (modeNormConst_pos c.mode).le hv_pos.le) (Real.exp_pos _).le
  have hgap_mul :
      ((1 - (c.lowerGapHi : ℝ) / (SCALE : ℝ)) * (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z)) ≤
        modeVolumeX c.mode (N : ℝ) * sieveVolume N Z *
          (1 - (rosserExpectedGap (fun p => 1 / ((p : ℝ) - 1)) hGrid.allPrimes).2 c.lowerCap) := by
    have := mul_le_mul_of_nonneg_left (by linarith [hGrid.hLowerGap] :
      1 - (c.lowerGapHi : ℝ) / (SCALE : ℝ) ≤
        1 - (rosserExpectedGap (fun p => 1 / ((p : ℝ) - 1)) hGrid.allPrimes).2 c.lowerCap) hXV_pos.le
    linarith
  have hcast : (((SCALE - c.lowerGapHi - lowerCharge : ℤ) : ℝ) / (SCALE : ℝ)) =
      1 - (c.lowerGapHi : ℝ) / (SCALE : ℝ) - (lowerCharge : ℝ) / (SCALE : ℝ) := by
    push_cast
    rw [sub_div, sub_div, div_self hS.ne']
  rw [hcast]
  by_cases hm0 : c.lowerMode = 0
  · simp only [hm0, beq_self_eq_true, ↓reduceIte] at hchg
    obtain ⟨hc_nn, hrem_d⟩ := hProg.hPlainLower hm0
    have habs := abs_rosserDivisorSum_le_supportCount (fun d => progressionRem c.mode N d) primesN
      (mul_nonneg (div_nonneg (by exact_mod_cast hc_nn) hS.le) (Real.sqrt_nonneg _))
      true c.lowerCap hrem_d
    have hcnt_le : (rosserSupportCount true c.lowerCap primesN : ℝ) ≤
        (rosserSupportCount true c.lowerCap hGrid.allPrimes : ℝ) := by
      exact_mod_cast rosserSupportCount_filter_le (fun q => decide (¬ q.1 ∣ N))
        hGrid.allPrimes true c.lowerCap
    have hsqrt_le := sqrt_div_XV_le_unit c.mode hN hlo hv_pos hGrid.hVolLo
    have hcoeff_mem := sciHi_ofScaled12_mem (div_nonneg (by exact_mod_cast hc_nn) hS.le) le_rfl
    have hchg_encl := SciHi.toScaleHi_mem
      (SciHi.mul_mem hunit_nn (by positivity) hGrid.hUnit
        (SciHi.mul_mem (div_nonneg (by exact_mod_cast hc_nn) hS.le) (Nat.cast_nonneg _)
          hcoeff_mem (hGrid.hLowerCount hm0))) hchg
    have hrem_le :
        |rosserDivisorSum (fun d => progressionRem c.mode N d) true c.lowerCap primesN| /
          (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z) ≤ (lowerCharge : ℝ) / (SCALE : ℝ) :=
      calc
        |rosserDivisorSum (fun d => progressionRem c.mode N d) true c.lowerCap primesN| /
            (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z)
            ≤ ((rosserSupportCount true c.lowerCap primesN : ℝ) *
                (((ordCoeffAt grid c c.lowerCap : ℝ) / (SCALE : ℝ)) * Real.sqrt (N : ℝ))) /
                (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z) :=
              div_le_div_of_nonneg_right habs hXV_pos.le
        _ = (Real.sqrt (N : ℝ) / (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z)) *
              (((ordCoeffAt grid c c.lowerCap : ℝ) / (SCALE : ℝ)) *
                (rosserSupportCount true c.lowerCap primesN : ℝ)) := by ring
        _ ≤ unitReal *
              (((ordCoeffAt grid c c.lowerCap : ℝ) / (SCALE : ℝ)) *
                (rosserSupportCount true c.lowerCap hGrid.allPrimes : ℝ)) :=
              mul_le_mul hsqrt_le
                (mul_le_mul_of_nonneg_left hcnt_le (div_nonneg (by exact_mod_cast hc_nn) hS.le))
                (by positivity) hunit_nn
        _ ≤ (lowerCharge : ℝ) / (SCALE : ℝ) := hchg_encl
    have hrem_mul := (div_le_iff₀ hXV_pos).mp hrem_le
    linarith
  · by_cases hm1 : c.lowerMode = 1
    · simp only [hm1, beq_iff_eq, one_ne_zero, ↓reduceIte] at hchg
      obtain ⟨hc_nn, hfold1⟩ := hProg.hFoldedLower1 hm1
      have hlfc_nn := sciHi_val_nonneg_of_isWF hlfc_wf
      have hchg_encl := SciHi.toScaleHi_mem
        (SciHi.mul_mem hunit_nn (by positivity) hGrid.hUnit
          (SciHi.mul_mem (div_nonneg (by exact_mod_cast hc_nn) hS.le) hlfc_nn
            (sciHi_ofScaled12_mem (div_nonneg (by exact_mod_cast hc_nn) hS.le) le_rfl)
            (sciHi_self_mem_of_isWF hlfc_wf))) hchg
      have hrem_mul := (div_le_iff₀ hXV_pos).mp (hfold1.trans hchg_encl)
      linarith
    · by_cases hm2 : c.lowerMode = 2 ∧ c.mode = .quad
      · rcases hm2 with ⟨hm2, hquad⟩
        simp only [hm2, hquad, beq_iff_eq, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
          ↓reduceIte] at hchg
        have hfold2 := hProg.hFoldedLower2 hm2 hquad
        have h35_ge : (0 : ℝ) ≤ ((GridI.ofRatParts 3 5).hi : ℝ) / (SCALE : ℝ) :=
          le_trans (by norm_num : (0 : ℝ) ≤ (3 : ℝ) / 5)
            (by simpa using (GridI.ofRatParts_mem 3 (by norm_num : 0 < 5)).2)
        have hbc_nn : (0 : ℝ) ≤ (((GridI.ofRatParts 3 5).hi + c.extraHi : ℤ) : ℝ) / (SCALE : ℝ) := by
          push_cast; rw [add_div]
          exact add_nonneg h35_ge (div_nonneg (by exact_mod_cast hextra_nn) hS.le)
        have hlfc_nn := sciHi_val_nonneg_of_isWF hlfc_wf
        have hlfd_nn := sciHi_val_nonneg_of_isWF hlfd_wf
        have hdc_nn : 0 ≤ modeDegSlope .quad c.stepInv := by
          unfold modeDegSlope modeLogSlope; positivity
        have hdc_mem := degSlope_mem .quad hsi
        have hchg_encl := SciHi.toScaleHi_mem
          (SciHi.mul_mem hunit_nn (by positivity) hGrid.hUnit
            (sciHi_add_mem (mul_nonneg hbc_nn hlfc_nn) (mul_nonneg hdc_nn hlfd_nn)
              (SciHi.mul_mem hbc_nn hlfc_nn (sciHi_ofScaled12_mem hbc_nn le_rfl) (sciHi_self_mem_of_isWF hlfc_wf))
              (SciHi.mul_mem hdc_nn hlfd_nn hdc_mem (sciHi_self_mem_of_isWF hlfd_wf)))) hchg
        have hrem_mul := (div_le_iff₀ hXV_pos).mp (hfold2.trans hchg_encl)
        linarith
      · have hnone : (c.lowerMode == 0) = false ∧ (c.lowerMode == 1) = false ∧
            (c.lowerMode == 2 && c.mode == .quad) = false := by
          refine ⟨beq_false_of_ne hm0, beq_false_of_ne hm1, ?_⟩
          by_cases h2 : c.lowerMode = 2
          · have hnq : c.mode ≠ .quad := fun hq => hm2 ⟨h2, hq⟩
            simp [h2, hnq]
          · simp [h2]
        simp [hnone.1, hnone.2.1, hnone.2.2] at hchg

/-! ## Section 7: Top-Level Certified Ordinary Budget Soundness (`ordinary_cert_sound`) -/

/-- Exact executable computation of the cell's certified `ordinaryLo : ℤ` matching `CertTypes.checkCellCert`. -/
def certOrdinaryLo (grids : SharedPrimeGrids) (dpTab : DpRowTab) (c : FiniteCellCert) : Option Int := do
  let grid ← findPrimeGrid grids c.stepInv
  let lowerChgOpt : Option Int :=
    if c.lowerMode == 0 then
      let coeffSci := SciHi.ofScaled12 (ordCoeffAt grid c c.lowerCap)
      (c.unitSci.mul (coeffSci.mul c.lowerCountSci)).toScaleHi
    else if c.lowerMode == 1 then
      let coeffSci := SciHi.ofScaled12 (ordCoeffAt grid c c.lowerCap)
      (c.unitSci.mul (coeffSci.mul c.lowerFoldCntSci)).toScaleHi
    else if c.lowerMode == 2 && c.mode == .quad then
      let bc := SciHi.ofScaled12 ((GridI.ofRatParts 3 5).hi + c.extraHi)
      let dc := SciHi.ofScaled12 (GridI.ofRatParts 50 (193 * c.stepInv)).hi
      (c.unitSci.mul ((bc.mul c.lowerFoldCntSci).add (dc.mul c.lowerFoldDegSci))).toScaleHi
    else none
  let lowerCharge ← lowerChgOpt
  let lowerLo := SCALE - c.lowerGapHi - lowerCharge
  let degSlopeSci : SciHi := match c.mode with
    | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 (193 * c.stepInv)).hi
    | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 (80 * c.stepInv)).hi
  let logSlopeSci : SciHi := match c.mode with
    | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 193).hi
    | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 80).hi
  let (jEndFirst, firstSum) ←
    checkWitRunTree grids grid dpTab c degSlopeSci logSlopeSci 1 (c.zBin + 1) c.firstWits
  if jEndFirst != c.yBin + 1 then none else
  let subtractionHi := ceilDiv firstSum 2
  let sqCutoff := c.ordCap / 2
  if sqCutoff < c.zBin then none else
  let (jEndSq, sqSum) ←
    checkWitRunTree grids grid dpTab c degSlopeSci logSlopeSci 2 (c.zBin + 1) c.squareWits
  if jEndSq != sqCutoff + 1 then none else
  let endHi := c.tailHi + c.endpointOrdHi
  some (lowerLo - subtractionHi - sqSum - endHi)

/-- Extracted structural certificate data guaranteed whenever `CertTypes.checkCellCert` returns `true`. -/
structure CheckedCellData (grids : SharedPrimeGrids) (dpTab : DpRowTab)
    (envTab : EnvTab) (qrTab : QrTab) (c : FiniteCellCert) where
  grid         : SharedPrimeGrid
  hFindGrid    : findPrimeGrid grids c.stepInv = some grid
  haDen        : 0 < c.aDen
  hbDen        : 0 < c.bDen
  hstepInv     : 0 < c.stepInv
  ha42         : 4283 * c.aDen ≤ c.aNum * 100
  hab          : c.aNum * c.bDen < c.bNum * c.aDen
  hz_pos       : 0 < c.zBin
  hz_lt_y      : c.zBin < c.yBin
  hy_le_cap    : c.yBin ≤ c.ordCap
  hb_lt_z3y    : c.bNum * c.stepInv < (c.zBin + 3 * c.yBin) * c.bDen
  hvolPos      : 0 < c.volumeLo
  hextra_nn    : 0 ≤ c.extraHi
  hlowerCap_ge : c.zBin ≤ c.lowerCap
  hlfc_wf      : c.lowerFoldCntSci.isWF = true
  hlfd_wf      : c.lowerFoldDegSci.isWF = true
  lowerCharge  : ℤ
  hLowerChg    :
    (if c.lowerMode == 0 then
      let coeffSci := SciHi.ofScaled12 (ordCoeffAt grid c c.lowerCap)
      (c.unitSci.mul (coeffSci.mul c.lowerCountSci)).toScaleHi
    else if c.lowerMode == 1 then
      let coeffSci := SciHi.ofScaled12 (ordCoeffAt grid c c.lowerCap)
      (c.unitSci.mul (coeffSci.mul c.lowerFoldCntSci)).toScaleHi
    else if c.lowerMode == 2 && c.mode == .quad then
      let bc := SciHi.ofScaled12 ((GridI.ofRatParts 3 5).hi + c.extraHi)
      let dc := SciHi.ofScaled12 (GridI.ofRatParts 50 (193 * c.stepInv)).hi
      (c.unitSci.mul ((bc.mul c.lowerFoldCntSci).add (dc.mul c.lowerFoldDegSci))).toScaleHi
    else none) = some lowerCharge
  firstSum     : ℤ
  hFirstWits   :
    checkWitRunTree grids grid dpTab c
      (match c.mode with
       | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 (193 * c.stepInv)).hi
       | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 (80 * c.stepInv)).hi)
      (match c.mode with
       | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 193).hi
       | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 80).hi)
      1 (c.zBin + 1) c.firstWits = some (c.yBin + 1, firstSum)
  hSqCut       : c.zBin ≤ c.ordCap / 2
  sqSum        : ℤ
  hSqWits      :
    checkWitRunTree grids grid dpTab c
      (match c.mode with
       | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 (193 * c.stepInv)).hi
       | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 (80 * c.stepInv)).hi)
      (match c.mode with
       | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 193).hi
       | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 80).hi)
      2 (c.zBin + 1) c.squareWits = some (c.ordCap / 2 + 1, sqSum)
  ordinaryLo   : ℤ
  hOrdEq       : ordinaryLo = (SCALE - c.lowerGapHi - lowerCharge) - ceilDiv firstSum 2 - sqSum - (c.tailHi + c.endpointOrdHi)
  hCertOrd     : certOrdinaryLo grids dpTab c = some ordinaryLo
  totMainHi    : ℤ
  totRemHi     : ℤ
  totEndHi     : ℤ
  hSwitch      : foldSwitchGroups grids envTab qrTab c c.switchGroups 0 0 0 = some (totMainHi, totRemHi, totEndHi)
  hNetEq       : c.netMarginLo = ordinaryLo - totMainHi - totRemHi - totEndHi
  hNetPos      : 0 < c.netMarginLo

private theorem of_ite_false_eq_true {P : Prop} [Decidable P] {b : Bool}
    (h : (if P then false else b) = true) : ¬ P ∧ b = true := by
  by_cases hP : P
  · simp [hP] at h
  · exact ⟨hP, by simpa [hP] using h⟩

/-- Extract all checked cell invariants and ordinary/switched witnesses from `checkCellCert = true`. -/
theorem checkCellCert_extract {grids : SharedPrimeGrids} {heads : SharedFoldedHeads}
    {dpTab : DpRowTab} {envTab : EnvTab} {qrTab : QrTab} {c : FiniteCellCert}
    (hchk : checkCellCert grids heads dpTab envTab qrTab c = true) :
    Nonempty (CheckedCellData grids dpTab envTab qrTab c) := by
  unfold checkCellCert at hchk
  obtain ⟨h1, hchk⟩ := of_ite_false_eq_true hchk
  obtain ⟨h2, hchk⟩ := of_ite_false_eq_true hchk
  obtain ⟨h3, hchk⟩ := of_ite_false_eq_true hchk
  obtain ⟨h4, hchk⟩ := of_ite_false_eq_true hchk
  obtain ⟨_, hchk⟩ := of_ite_false_eq_true hchk
  obtain ⟨h6, hchk⟩ := of_ite_false_eq_true hchk
  obtain ⟨_, hchk⟩ := of_ite_false_eq_true hchk
  obtain ⟨_, hchk⟩ := of_ite_false_eq_true hchk
  obtain ⟨_, hchk⟩ := of_ite_false_eq_true hchk
  obtain ⟨_, hchk⟩ := of_ite_false_eq_true hchk
  obtain ⟨h11, hchk⟩ := of_ite_false_eq_true hchk
  have ⟨haDen, hbDen, hsi⟩ : 0 < c.aDen ∧ 0 < c.bDen ∧ 0 < c.stepInv := by
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h1
    exact ⟨Nat.pos_of_ne_zero h1.1.1.1, Nat.pos_of_ne_zero h1.1.1.2, Nat.pos_of_ne_zero h1.1.2⟩
  have ha42 : 4283 * c.aDen ≤ c.aNum * 100 := le_of_not_gt h2
  have hab : c.aNum * c.bDen < c.bNum * c.aDen := lt_of_not_ge h3
  have ⟨hz_pos, hz_lt_y, hy_le_cap⟩ : 0 < c.zBin ∧ c.zBin < c.yBin ∧ c.yBin ≤ c.ordCap := by
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_or, not_not] at h4
    exact ⟨h4.1.1, h4.1.2, h4.2⟩
  have hb_lt_z3y : c.bNum * c.stepInv < (c.zBin + 3 * c.yBin) * c.bDen := lt_of_not_ge h6
  have ⟨hlfc_wf, hlfd_wf⟩ : c.lowerFoldCntSci.isWF = true ∧ c.lowerFoldDegSci.isWF = true := by
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at h11
    exact ⟨h11.1.2, h11.2⟩
  cases hfg : findPrimeGrid grids c.stepInv with
  | none => simp [hfg] at hchk
  | some grid =>
    simp only [hfg] at hchk
    obtain ⟨h12, hchk⟩ := of_ite_false_eq_true hchk
    obtain ⟨_, hchk⟩ := of_ite_false_eq_true hchk
    obtain ⟨h14, hchk⟩ := of_ite_false_eq_true hchk
    have ⟨hvolPos, hextra_nn⟩ : 0 < c.volumeLo ∧ 0 ≤ c.extraHi := by
      simp only [Bool.or_eq_true, bleInt_eq, bltInt_eq, decide_eq_true_eq, not_or, not_le, not_lt] at h12
      exact ⟨h12.1.1, h12.1.2⟩
    have hlowerCap_ge : c.zBin ≤ c.lowerCap := by
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_or, not_not] at h14
      exact h14.1
    cases hlc : (if c.lowerMode == 0 then
          (c.unitSci.mul ((SciHi.ofScaled12 (ordCoeffAt grid c c.lowerCap)).mul c.lowerCountSci)).toScaleHi
        else if c.lowerMode == 1 then
          (c.unitSci.mul ((SciHi.ofScaled12 (ordCoeffAt grid c c.lowerCap)).mul c.lowerFoldCntSci)).toScaleHi
        else if c.lowerMode == 2 && c.mode == .quad then
          (c.unitSci.mul (((SciHi.ofScaled12 ((GridI.ofRatParts 3 5).hi + c.extraHi)).mul c.lowerFoldCntSci).add
            ((SciHi.ofScaled12 (GridI.ofRatParts 50 (193 * c.stepInv)).hi).mul c.lowerFoldDegSci))).toScaleHi
        else none) with
    | none =>
      rw [hlc] at hchk; dsimp only at hchk; cases hchk
    | some lowerCharge =>
      rw [hlc] at hchk; dsimp only at hchk
      have hfinish : ∀ (degS logS : SciHi) (firstSum sqSum totMainHi totRemHi totEndHi : ℤ),
          degS = (match c.mode with
            | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 (193 * c.stepInv)).hi
            | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 (80 * c.stepInv)).hi) →
          logS = (match c.mode with
            | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 193).hi
            | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 80).hi) →
          checkWitRunTree grids grid dpTab c degS logS 1 (c.zBin + 1) c.firstWits =
            some (c.yBin + 1, firstSum) →
          ¬ c.ordCap / 2 < c.zBin →
          checkWitRunTree grids grid dpTab c degS logS 2 (c.zBin + 1) c.squareWits =
            some (c.ordCap / 2 + 1, sqSum) →
          foldSwitchGroups grids envTab qrTab c c.switchGroups 0 0 0 =
            some (totMainHi, totRemHi, totEndHi) →
          c.netMarginLo = ((SCALE - c.lowerGapHi - lowerCharge) - ceilDiv firstSum 2 - sqSum -
            (c.tailHi + c.endpointOrdHi)) - totMainHi - totRemHi - totEndHi →
          0 < c.netMarginLo →
          Nonempty (CheckedCellData grids dpTab envTab qrTab c) := by
        intro degS logS firstSum sqSum totMainHi totRemHi totEndHi hdeg hlog hfw hsqc hsw hfsg hNetEq hNetPos
        subst hdeg; subst hlog
        have hSqCut : c.zBin ≤ c.ordCap / 2 := le_of_not_gt hsqc
        have hCertOrd : certOrdinaryLo grids dpTab c =
            some ((SCALE - c.lowerGapHi - lowerCharge) - ceilDiv firstSum 2 - sqSum -
              (c.tailHi + c.endpointOrdHi)) := by
          unfold certOrdinaryLo
          dsimp only [Bind.bind, Option.bind]
          rw [hfg]; dsimp only
          rw [hlc]; dsimp only
          cases hm : c.mode <;> (
            simp only [hm] at hfw hsw ⊢
            rw [hfw]; dsimp only
            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hsqc]
            rw [hsw]; dsimp only
            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte])
        exact ⟨{
          grid := grid
          hFindGrid := hfg
          haDen := haDen
          hbDen := hbDen
          hstepInv := hsi
          ha42 := ha42
          hab := hab
          hz_pos := hz_pos
          hz_lt_y := hz_lt_y
          hy_le_cap := hy_le_cap
          hb_lt_z3y := hb_lt_z3y
          hvolPos := hvolPos
          hextra_nn := hextra_nn
          hlowerCap_ge := hlowerCap_ge
          hlfc_wf := hlfc_wf
          hlfd_wf := hlfd_wf
          lowerCharge := lowerCharge
          hLowerChg := hlc
          firstSum := firstSum
          hFirstWits := by cases hm : c.mode <;> simpa [hm] using hfw
          hSqCut := hSqCut
          sqSum := sqSum
          hSqWits := by cases hm : c.mode <;> simpa [hm] using hsw
          ordinaryLo := (SCALE - c.lowerGapHi - lowerCharge) - ceilDiv firstSum 2 - sqSum -
            (c.tailHi + c.endpointOrdHi)
          hOrdEq := rfl
          hCertOrd := hCertOrd
          totMainHi := totMainHi
          totRemHi := totRemHi
          totEndHi := totEndHi
          hSwitch := hfsg
          hNetEq := hNetEq
          hNetPos := hNetPos
        }⟩
      cases hm : c.mode
      · simp only [hm] at hchk
        cases hfw : checkWitRunTree grids grid dpTab c
            (SciHi.ofScaled12 (GridI.ofRatParts 50 (193 * c.stepInv)).hi)
            (SciHi.ofScaled12 (GridI.ofRatParts 50 193).hi) 1 (c.zBin + 1) c.firstWits with
        | none => rw [hfw] at hchk; dsimp only at hchk; cases hchk
        | some pair1 =>
          rcases pair1 with ⟨jEnd1, firstSum⟩
          rw [hfw] at hchk; dsimp only at hchk
          obtain ⟨hje1, hchk1⟩ := of_ite_false_eq_true hchk
          obtain ⟨hsqc, hchk2⟩ := of_ite_false_eq_true hchk1
          have hj1_eq : jEnd1 = c.yBin + 1 := by simpa using hje1
          subst hj1_eq
          cases hsw : checkWitRunTree grids grid dpTab c
              (SciHi.ofScaled12 (GridI.ofRatParts 50 (193 * c.stepInv)).hi)
              (SciHi.ofScaled12 (GridI.ofRatParts 50 193).hi) 2 (c.zBin + 1) c.squareWits with
          | none => rw [hsw] at hchk2; dsimp only at hchk2; cases hchk2
          | some pair2 =>
            rcases pair2 with ⟨jEnd2, sqSum⟩
            rw [hsw] at hchk2; dsimp only at hchk2
            obtain ⟨hje2, hchk3⟩ := of_ite_false_eq_true hchk2
            have hj2_eq : jEnd2 = c.ordCap / 2 + 1 := by simpa using hje2
            subst hj2_eq
            cases hfsg : foldSwitchGroups grids envTab qrTab c c.switchGroups 0 0 0 with
            | none => rw [hfsg] at hchk3; dsimp only at hchk3; cases hchk3
            | some triple =>
              rcases triple with ⟨totMainHi, totRemHi, totEndHi⟩
              rw [hfsg] at hchk3; dsimp only at hchk3
              obtain ⟨hnet, hchk4⟩ := of_ite_false_eq_true hchk3
              have hNetEq : c.netMarginLo =
                  ((SCALE - c.lowerGapHi - lowerCharge) - ceilDiv firstSum 2 - sqSum -
                    (c.tailHi + c.endpointOrdHi)) - totMainHi - totRemHi - totEndHi := by
                simpa using hnet
              simp only [Bool.and_eq_true, bltInt_eq, decide_eq_true_eq] at hchk4
              exact hfinish _ _ firstSum sqSum totMainHi totRemHi totEndHi
                (by simp [hm]) (by simp [hm]) hfw hsqc hsw hfsg hNetEq (hNetEq ▸ hchk4.1)
      · simp only [hm] at hchk
        cases hfw : checkWitRunTree grids grid dpTab c
            (SciHi.ofScaled12 (GridI.ofRatParts 43 (80 * c.stepInv)).hi)
            (SciHi.ofScaled12 (GridI.ofRatParts 43 80).hi) 1 (c.zBin + 1) c.firstWits with
        | none => rw [hfw] at hchk; dsimp only at hchk; cases hchk
        | some pair1 =>
          rcases pair1 with ⟨jEnd1, firstSum⟩
          rw [hfw] at hchk; dsimp only at hchk
          obtain ⟨hje1, hchk1⟩ := of_ite_false_eq_true hchk
          obtain ⟨hsqc, hchk2⟩ := of_ite_false_eq_true hchk1
          have hj1_eq : jEnd1 = c.yBin + 1 := by simpa using hje1
          subst hj1_eq
          cases hsw : checkWitRunTree grids grid dpTab c
              (SciHi.ofScaled12 (GridI.ofRatParts 43 (80 * c.stepInv)).hi)
              (SciHi.ofScaled12 (GridI.ofRatParts 43 80).hi) 2 (c.zBin + 1) c.squareWits with
          | none => rw [hsw] at hchk2; dsimp only at hchk2; cases hchk2
          | some pair2 =>
            rcases pair2 with ⟨jEnd2, sqSum⟩
            rw [hsw] at hchk2; dsimp only at hchk2
            obtain ⟨hje2, hchk3⟩ := of_ite_false_eq_true hchk2
            have hj2_eq : jEnd2 = c.ordCap / 2 + 1 := by simpa using hje2
            subst hj2_eq
            cases hfsg : foldSwitchGroups grids envTab qrTab c c.switchGroups 0 0 0 with
            | none => rw [hfsg] at hchk3; dsimp only at hchk3; cases hchk3
            | some triple =>
              rcases triple with ⟨totMainHi, totRemHi, totEndHi⟩
              rw [hfsg] at hchk3; dsimp only at hchk3
              obtain ⟨hnet, hchk4⟩ := of_ite_false_eq_true hchk3
              have hNetEq : c.netMarginLo =
                  ((SCALE - c.lowerGapHi - lowerCharge) - ceilDiv firstSum 2 - sqSum -
                    (c.tailHi + c.endpointOrdHi)) - totMainHi - totRemHi - totEndHi := by
                simpa using hnet
              simp only [Bool.and_eq_true, bltInt_eq, decide_eq_true_eq] at hchk4
              exact hfinish _ _ firstSum sqSum totMainHi totRemHi totEndHi
                (by simp [hm]) (by simp [hm]) hfw hsqc hsw hfsg hNetEq (hNetEq ▸ hchk4.1)

/-- **Main Certified Ordinary Budget Soundness Theorem (`ordinary_cert_sound_strict`)**:
    Whenever `checkCellCert` succeeds on `c : FiniteCellCert`, `certOrdinaryLo` returns
    `some ordinaryLo`, and `Even N` satisfies `c.aNum / c.aDen ≤ Real.log N ≤ c.bNum / c.bDen`,
    under `PrimeGridHyp` and `ProgressionBoundHyp`:
    `((ordinaryLo : ℝ) / SCALE) * (X(c.mode, N) * V_N(z))` lower-bounds
    `ordinaryScore c.mode N Z Y - (if (N - 1).Prime ∧ 1 ≤ N then primeShiftWeight c.mode N (N - 1) else 0)`! -/
theorem ordinary_cert_sound_strict
    {grids : SharedPrimeGrids} {heads : SharedFoldedHeads}
    {dpTab : DpRowTab} {envTab : EnvTab} {qrTab : QrTab} {c : FiniteCellCert}
    {grid : SharedPrimeGrid} {ordinaryLo : ℤ} {N : ℕ}
    (hchk : checkCellCert grids heads dpTab envTab qrTab c = true)
    (hfg : findPrimeGrid grids c.stepInv = some grid)
    (hord : certOrdinaryLo grids dpTab c = some ordinaryLo)
    (heven : Even N)
    (hlo : (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ))
    (hhi : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ))
    (hGrid : PrimeGridHyp grids grid dpTab c N)
    (hProg : ProgressionBoundHyp grids grid dpTab c N hGrid) :
    let Z := Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))
    let Y := Real.exp ((c.yBin : ℝ) / (c.stepInv : ℝ))
    ((ordinaryLo : ℝ) / (SCALE : ℝ)) * (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z) ≤
      ordinaryScore c.mode N Z Y -
        (if (N - 1).Prime ∧ 1 ≤ N then primeShiftWeight c.mode N (N - 1) else 0) := by
  intro Z Y
  obtain ⟨d⟩ := checkCellCert_extract hchk
  have hgrid_eq : d.grid = grid := Option.some.inj (d.hFindGrid.symm.trans hfg)
  subst hgrid_eq
  have hord_eq : d.ordinaryLo = ordinaryLo := Option.some.inj (d.hCertOrd.symm.trans hord)
  subst hord_eq
  -- Deduce `4 ≤ N` from `42.83 ≤ a ≤ Real.log N`
  have ha42R : (4283 / 100 : ℝ) ≤ (c.aNum : ℝ) / (c.aDen : ℝ) := by
    have haDenR : (0 : ℝ) < (c.aDen : ℝ) := Nat.cast_pos.mpr d.haDen
    rw [div_le_div_iff₀ (by norm_num) haDenR]
    exact_mod_cast d.ha42
  have hlogN_ge42 : (42 : ℝ) ≤ Real.log (N : ℝ) := by linarith
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by lia
    subst hN0; simp at hlogN_ge42; linarith
  have hN4 : 4 ≤ N := by
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpow : (2 : ℝ) ^ 42 ≤ (N : ℝ) := by
      calc
        (2 : ℝ) ^ 42 ≤ (Real.exp 1) ^ 42 := pow_le_pow_left₀ (by norm_num) hexp1 42
        _ = Real.exp 42 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ (N : ℝ) := (Real.le_log_iff_exp_le (Nat.cast_pos.mpr hN_pos)).mp hlogN_ge42
    have h4R : (4 : ℝ) ≤ (N : ℝ) := le_trans (by norm_num) hpow
    exact_mod_cast h4R
  have hS := SCALE_real_pos
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hVN_pos : 0 < sieveVolume N Z := sieveVolume_pos_of_even heven Z
  have hXV_pos : 0 < modeVolumeX c.mode (N : ℝ) * sieveVolume N Z :=
    mul_pos (modeVolumeX_pos c.mode hNR) hVN_pos
  have hv_pos : (0 : ℝ) < hGrid.volReal := hGrid.hVolPos
  -- 1. Lower bound on `sievedVonMangoldt`
  have hLow := lowerLo_sound heven hN_pos d.hstepInv d.hvolPos d.hlowerCap_ge d.hextra_nn
    d.hlfc_wf d.hlfd_wf hlo hGrid hProg d.hLowerChg
  -- 2. First-factor subtraction upper bound on `mediumPrimesReal N Z Y`
  have hFirst_tree := (checkWitRunTree_sound heven hN_pos d.hstepInv d.haDen d.hbDen d.hvolPos
    hlo hhi (Or.inl rfl) hGrid hProg c.firstWits (c.zBin + 1) (c.yBin + 1) d.firstSum
    le_rfl (by lia) (fun _ _ h => Or.inl ⟨rfl, h⟩) d.hFirstWits).2
  have hFirst_med :
      (1 / 2 : ℝ) * (∑ q ∈ mediumPrimesReal N Z Y,
        ∑ p ∈ (sievedPrimesReal N Z).filter (fun p => q ∣ N - p), primeShiftWeight c.mode N p) ≤
        ((ceilDiv d.firstSum 2 : ℤ) : ℝ) / (SCALE : ℝ) *
          (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z) := by
    rw [sum_mediumPrimes_eq_sum_bins d.hstepInv d.hz_lt_y.le]
    have hvm_le :
        (∑ j ∈ Finset.Ico (c.zBin + 1) (c.yBin + 1), ∑ q ∈ primeBinSet N c.stepInv j,
          ∑ p ∈ (sievedPrimesReal N Z).filter (fun p => q ∣ N - p), primeShiftWeight c.mode N p) ≤
        ∑ j ∈ Finset.Ico (c.zBin + 1) (c.yBin + 1), ∑ q ∈ primeBinSet N c.stepInv j,
          sievedVonMangoldtDvd c.mode N Z (q ^ 1) := by
      refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun q _ => ?_
      simpa only [pow_one] using sum_sievedPrimes_dvd_le_vonMangoldt c.mode (Z := Z) q
    have hdiv :
        (1 / 2 : ℝ) *
          ((∑ j ∈ Finset.Ico (c.zBin + 1) (c.yBin + 1), ∑ q ∈ primeBinSet N c.stepInv j,
            sievedVonMangoldtDvd c.mode N Z (q ^ 1)) /
            (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z)) ≤
          ((ceilDiv d.firstSum 2 : ℤ) : ℝ) / (SCALE : ℝ) :=
      half_le_ceilDiv_two_scale ((div_le_iff₀ hXV_pos).mpr hFirst_tree)
    have hmul := (div_le_iff₀ hXV_pos).mp (by
      calc
        ((1 / 2 : ℝ) * (∑ j ∈ Finset.Ico (c.zBin + 1) (c.yBin + 1), ∑ q ∈ primeBinSet N c.stepInv j,
            sievedVonMangoldtDvd c.mode N Z (q ^ 1))) / (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z)
            = (1 / 2 : ℝ) * ((∑ j ∈ Finset.Ico (c.zBin + 1) (c.yBin + 1), ∑ q ∈ primeBinSet N c.stepInv j,
                sievedVonMangoldtDvd c.mode N Z (q ^ 1)) / (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z)) := by ring
        _ ≤ ((ceilDiv d.firstSum 2 : ℤ) : ℝ) / (SCALE : ℝ) := hdiv)
    linarith
  -- 3. Square-factor upper bound: sieved bins `[zBin+1, ordCap/2]` + unsieved square tail `> exp((ordCap/2)/stepInv)`
  have hSq_tree := (checkWitRunTree_sound heven hN_pos d.hstepInv d.haDen d.hbDen d.hvolPos
    hlo hhi (Or.inr rfl) hGrid hProg c.squareWits (c.zBin + 1) (c.ordCap / 2 + 1) d.sqSum
    le_rfl (by lia) (fun _ _ h => Or.inr ⟨rfl, h⟩) d.hSqWits).2
  have hSq_bins :
      (∑ j ∈ Finset.Ico (c.zBin + 1) (c.ordCap / 2 + 1), ∑ q ∈ primeBinSet N c.stepInv j,
        ∑ p ∈ (sievedPrimesReal N Z).filter (fun p => q ^ 2 ∣ N - p), primeShiftWeight c.mode N p) ≤
        ((d.sqSum : ℝ) / (SCALE : ℝ)) * (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z) := by
    calc
      (∑ j ∈ Finset.Ico (c.zBin + 1) (c.ordCap / 2 + 1), ∑ q ∈ primeBinSet N c.stepInv j,
          ∑ p ∈ (sievedPrimesReal N Z).filter (fun p => q ^ 2 ∣ N - p), primeShiftWeight c.mode N p)
          ≤ ∑ j ∈ Finset.Ico (c.zBin + 1) (c.ordCap / 2 + 1), ∑ q ∈ primeBinSet N c.stepInv j,
              sievedVonMangoldtDvd c.mode N Z (q ^ 2) :=
            Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun q _ =>
              sum_sievedPrimes_dvd_le_vonMangoldt c.mode (Z := Z) (q ^ 2)
      _ ≤ ((d.sqSum : ℝ) / (SCALE : ℝ)) * (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z) := hSq_tree
  have hSq_tail_raw := unsieved_square_tail_bound c.mode heven hN4 (Z := Z)
    (T := Real.exp (((c.ordCap / 2 : ℕ) : ℝ) / (c.stepInv : ℝ)))
  have hSq_tail_main :
      (Real.log (N : ℝ) / 2) *
        (∑ q ∈ largePrimesReal N (Real.exp (((c.ordCap / 2 : ℕ) : ℝ) / (c.stepInv : ℝ))),
          (1 : ℝ) / ((q : ℝ) ^ 2)) * modeVolumeX c.mode (N : ℝ) ≤
        ((c.tailHi : ℝ) / (SCALE : ℝ)) * (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z) := by
    have hsum_nn : 0 ≤ ∑ q ∈ largePrimesReal N (Real.exp (((c.ordCap / 2 : ℕ) : ℝ) / (c.stepInv : ℝ))),
        (1 : ℝ) / ((q : ℝ) ^ 2) := Finset.sum_nonneg fun _ _ => by positivity
    have hX_pos := modeVolumeX_pos c.mode hNR
    have hb_nn : 0 ≤ (c.bNum : ℝ) / (c.bDen : ℝ) := by positivity
    have h1 : Real.log (N : ℝ) / 2 ≤ ((c.bNum : ℝ) / (c.bDen : ℝ)) / (2 * hGrid.volReal) *
        sieveVolume N Z := by
      have hratio : 1 ≤ sieveVolume N Z / hGrid.volReal :=
        (one_le_div hv_pos).mpr hGrid.hVolLo
      calc
        Real.log (N : ℝ) / 2 ≤ ((c.bNum : ℝ) / (c.bDen : ℝ)) / 2 := by linarith
        _ = (((c.bNum : ℝ) / (c.bDen : ℝ)) / 2) * 1 := (mul_one _).symm
        _ ≤ (((c.bNum : ℝ) / (c.bDen : ℝ)) / 2) * (sieveVolume N Z / hGrid.volReal) :=
              mul_le_mul_of_nonneg_left hratio (by linarith)
        _ = ((c.bNum : ℝ) / (c.bDen : ℝ)) / (2 * hGrid.volReal) * sieveVolume N Z := by ring
    calc
      (Real.log (N : ℝ) / 2) *
          (∑ q ∈ largePrimesReal N (Real.exp (((c.ordCap / 2 : ℕ) : ℝ) / (c.stepInv : ℝ))),
            (1 : ℝ) / ((q : ℝ) ^ 2)) * modeVolumeX c.mode (N : ℝ)
          ≤ (((c.bNum : ℝ) / (c.bDen : ℝ)) / (2 * hGrid.volReal) * sieveVolume N Z) *
            (∑ q ∈ largePrimesReal N (Real.exp (((c.ordCap / 2 : ℕ) : ℝ) / (c.stepInv : ℝ))),
              (1 : ℝ) / ((q : ℝ) ^ 2)) * modeVolumeX c.mode (N : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ hX_pos.le
            exact mul_le_mul_of_nonneg_right h1 hsum_nn
      _ = ((((c.bNum : ℝ) / (c.bDen : ℝ)) / (2 * hGrid.volReal)) *
            (∑ q ∈ largePrimesReal N (Real.exp (((c.ordCap / 2 : ℕ) : ℝ) / (c.stepInv : ℝ))),
              (1 : ℝ) / ((q : ℝ) ^ 2))) * (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z) := by ring
      _ ≤ ((c.tailHi : ℝ) / (SCALE : ℝ)) * (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z) :=
            mul_le_mul_of_nonneg_right hGrid.hTail hXV_pos.le
  -- 4. Combine Von Mangoldt discrepancy + square-tail boundary + `p = N - 1` into `endpointOrdHi`
  have hVM_diff := vonMangoldt_sub_sievedPrimes_le c.mode (by lia : 2 ≤ N) (Z := Z)
  have hNm1_le : (if (N - 1).Prime ∧ 1 ≤ N then primeShiftWeight c.mode N (N - 1) else 0) ≤
      modeWeightMax c.mode * Real.log (N : ℝ) := by
    split_ifs with hc
    · exact primeShiftWeight_le_max_log c.mode hc.1.one_le (Nat.sub_le N 1)
    · exact mul_nonneg (modeWeightMax_pos c.mode).le (Real.log_nonneg (by exact_mod_cast (by lia : 1 ≤ N)))
  have hEnd_bound :
      modeWeightMax c.mode * (2 * Real.sqrt (N : ℝ) + 2) * Real.log (N : ℝ) ≤
        ((c.endpointOrdHi : ℝ) / (SCALE : ℝ)) * (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z) :=
    (endpoint_discrepancy_le c.mode ha42R hlo hv_pos hGrid.hVolLo).trans
      (mul_le_mul_of_nonneg_right hGrid.hEndpoint hXV_pos.le)
  -- 5. Assemble `ordinaryScore`!
  unfold ordinaryScore
  rw [sum_largePrimes_eq_sum_bins_add_tail d.hstepInv d.hSqCut]
  have hord_cast : ((d.ordinaryLo : ℝ) / (SCALE : ℝ)) =
      (((SCALE - c.lowerGapHi - d.lowerCharge : ℤ) : ℝ) / (SCALE : ℝ)) -
      ((ceilDiv d.firstSum 2 : ℤ) : ℝ) / (SCALE : ℝ) -
      (d.sqSum : ℝ) / (SCALE : ℝ) -
      (c.tailHi : ℝ) / (SCALE : ℝ) -
      (c.endpointOrdHi : ℝ) / (SCALE : ℝ) := by
    rw [d.hOrdEq]
    push_cast
    ring
  rw [hord_cast]
  linarith

/-- Non-strict ordinary budget soundness (`ordinary_cert_sound`):
    `((ordinaryLo : ℝ) / SCALE) * (X(c.mode, N) * V_N(z)) ≤ ordinaryScore c.mode N Z Y`. -/
theorem ordinary_cert_sound
    {grids : SharedPrimeGrids} {heads : SharedFoldedHeads}
    {dpTab : DpRowTab} {envTab : EnvTab} {qrTab : QrTab} {c : FiniteCellCert}
    {grid : SharedPrimeGrid} {ordinaryLo : ℤ} {N : ℕ}
    (hchk : checkCellCert grids heads dpTab envTab qrTab c = true)
    (hfg : findPrimeGrid grids c.stepInv = some grid)
    (hord : certOrdinaryLo grids dpTab c = some ordinaryLo)
    (heven : Even N)
    (hlo : (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ))
    (hhi : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ))
    (hGrid : PrimeGridHyp grids grid dpTab c N)
    (hProg : ProgressionBoundHyp grids grid dpTab c N hGrid) :
    let Z := Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))
    let Y := Real.exp ((c.yBin : ℝ) / (c.stepInv : ℝ))
    ((ordinaryLo : ℝ) / (SCALE : ℝ)) * (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z) ≤
      ordinaryScore c.mode N Z Y := by
  have hstr := ordinary_cert_sound_strict hchk hfg hord heven hlo hhi hGrid hProg
  have hnn : 0 ≤ (if (N - 1).Prime ∧ 1 ≤ N then primeShiftWeight c.mode N (N - 1) else 0) := by
    split_ifs with hc
    · exact primeShiftWeight_nonneg c.mode hc.1.one_le (Nat.sub_le N 1)
    · exact le_rfl
  dsimp only at hstr ⊢
  linarith

/-- **End-to-End Cell Combiner (`cell_chen_1p2_of_ordinary_and_switched`)**:
    Combines `checkCellCert = true`, `ordinary_cert_sound_strict`, `chen_pointwise_weighted_strict_ineq`,
    and any certified switched-side upper bound `switchedTripleSum ≤ (totMainHi + totRemHi + totEndHi) / SCALE * (X * V_N(z))`
    to prove `N = p + m` with `p` prime and `m` prime or semiprime (`2 ≤ m ∧ Ω(m) ≤ 2`)! -/
theorem cell_chen_1p2_of_ordinary_and_switched
    {grids : SharedPrimeGrids} {heads : SharedFoldedHeads}
    {dpTab : DpRowTab} {envTab : EnvTab} {qrTab : QrTab} {c : FiniteCellCert}
    {grid : SharedPrimeGrid} {totMainHi totRemHi totEndHi : ℤ} {N : ℕ}
    (hchk : checkCellCert grids heads dpTab envTab qrTab c = true)
    (hfg : findPrimeGrid grids c.stepInv = some grid)
    (hsw : foldSwitchGroups grids envTab qrTab c c.switchGroups 0 0 0 = some (totMainHi, totRemHi, totEndHi))
    (heven : Even N)
    (hlo : (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ))
    (hhi : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ))
    (hGrid : PrimeGridHyp grids grid dpTab c N)
    (hProg : ProgressionBoundHyp grids grid dpTab c N hGrid)
    (hSwBound :
      let Z := Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))
      let Y := Real.exp ((c.yBin : ℝ) / (c.stepInv : ℝ))
      switchedTripleSum c.mode N Z Y ≤
        (((totMainHi + totRemHi + totEndHi : ℤ) : ℝ) / (SCALE : ℝ)) *
          (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z)) :
    ∃ p m : ℕ, p.Prime ∧ p + m = N ∧ 2 ≤ m ∧ omegaMult m ≤ 2 ∧
      (m.Prime ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ m = q * r) := by
  obtain ⟨d⟩ := checkCellCert_extract hchk
  have hgrid_eq : d.grid = grid := Option.some.inj (d.hFindGrid.symm.trans hfg)
  subst hgrid_eq
  have hsw_eq : (d.totMainHi, d.totRemHi, d.totEndHi) = (totMainHi, totRemHi, totEndHi) :=
    Option.some.inj (d.hSwitch.symm.trans hsw)
  rcases Prod.mk.inj hsw_eq with ⟨rfl, hsw2⟩
  rcases Prod.mk.inj hsw2 with ⟨rfl, rfl⟩
  set Z := Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))
  set Y := Real.exp ((c.yBin : ℝ) / (c.stepInv : ℝ))
  have hsiR : (0 : ℝ) < (c.stepInv : ℝ) := Nat.cast_pos.mpr d.hstepInv
  have hbDenR : (0 : ℝ) < (c.bDen : ℝ) := Nat.cast_pos.mpr d.hbDen
  have haDenR : (0 : ℝ) < (c.aDen : ℝ) := Nat.cast_pos.mpr d.haDen
  have hZ1 : 1 ≤ Z := Real.one_le_exp (div_nonneg (Nat.cast_nonneg _) hsiR.le)
  have hZY : Z ≤ Y := Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (by exact_mod_cast d.hz_lt_y.le) hsiR.le)
  have ha42R : (4283 / 100 : ℝ) ≤ (c.aNum : ℝ) / (c.aDen : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) haDenR]; exact_mod_cast d.ha42
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by lia
    subst hN0; simp at hlo; linarith
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hb_lt : (c.bNum : ℝ) / (c.bDen : ℝ) <
      (c.zBin : ℝ) / (c.stepInv : ℝ) + 3 * ((c.yBin : ℝ) / (c.stepInv : ℝ)) := by
    have hnat : ((c.bNum * c.stepInv : ℕ) : ℝ) < (((c.zBin + 3 * c.yBin) * c.bDen : ℕ) : ℝ) := by
      exact_mod_cast d.hb_lt_z3y
    push_cast at hnat
    have hdiv : (c.bNum : ℝ) / (c.bDen : ℝ) < ((c.zBin : ℝ) + 3 * (c.yBin : ℝ)) / (c.stepInv : ℝ) := by
      rw [div_lt_div_iff₀ hbDenR hsiR]; linarith
    have heq : ((c.zBin : ℝ) + 3 * (c.yBin : ℝ)) / (c.stepInv : ℝ) =
        (c.zBin : ℝ) / (c.stepInv : ℝ) + 3 * ((c.yBin : ℝ) / (c.stepInv : ℝ)) := by ring
    linarith
  have hNY : (N : ℝ) < Z * Y ^ 3 := by
    have hlog_lt : Real.log (N : ℝ) <
        (c.zBin : ℝ) / (c.stepInv : ℝ) + 3 * ((c.yBin : ℝ) / (c.stepInv : ℝ)) :=
      lt_of_le_of_lt hhi hb_lt
    have hexp_lt := Real.exp_lt_exp.mpr hlog_lt
    rw [Real.exp_log hNR, Real.exp_add, show (3 : ℝ) * ((c.yBin : ℝ) / (c.stepInv : ℝ)) =
      ((3 : ℕ) : ℝ) * ((c.yBin : ℝ) / (c.stepInv : ℝ)) by push_cast; rfl, Real.exp_nat_mul] at hexp_lt
    exact hexp_lt
  have hOrd := ordinary_cert_sound_strict hchk hfg d.hCertOrd heven hlo hhi hGrid hProg
  have hChen := chen_pointwise_weighted_strict_ineq c.mode hZ1 hZY hNY
  have hXV_pos : 0 < modeVolumeX c.mode (N : ℝ) * sieveVolume N Z :=
    mul_pos (modeVolumeX_pos c.mode hNR) (sieveVolume_pos_of_even heven Z)
  have hnet_posR : (0 : ℝ) < (c.netMarginLo : ℝ) / (SCALE : ℝ) :=
    div_pos (by exact_mod_cast d.hNetPos) SCALE_real_pos
  have hnet_cast : ((c.netMarginLo : ℝ) / (SCALE : ℝ)) =
      ((d.ordinaryLo : ℝ) / (SCALE : ℝ)) -
        (((d.totMainHi + d.totRemHi + d.totEndHi : ℤ) : ℝ) / (SCALE : ℝ)) := by
    rw [d.hNetEq]; push_cast; ring
  have hpos_count : 0 < weightedChenCountStrict c.mode N := by
    have h1 : ((c.netMarginLo : ℝ) / (SCALE : ℝ)) * (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z) ≤
        weightedChenCountStrict c.mode N := by
      rw [hnet_cast]
      dsimp only at hOrd hSwBound
      linarith
    exact lt_of_lt_of_le (mul_pos hnet_posR hXV_pos) h1
  exact exists_prime_add_prime_or_semiprime_of_strict_pos hpos_count

end
end BuchstabSwitchingK2.FiniteSlabs
