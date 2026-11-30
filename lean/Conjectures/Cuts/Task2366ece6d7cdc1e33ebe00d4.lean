import Mathlib
import Conjectures.Goldbach.ExplicitPsiSubTheta

namespace GoldbachProperPowersIntegral

open Finset MeasureTheory Set
open scoped BigOperators

noncomputable def weightedSum (w : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, w n

noncomputable def properWeight (n : ℕ) : ℝ :=
  if n.Prime then 0 else ArithmeticFunction.vonMangoldt n

noncomputable def W : ℝ → ℝ := weightedSum properWeight

noncomputable def window (w : ℕ → ℝ) (δ y : ℝ) : ℝ :=
  weightedSum w ((1 + δ) * y) - weightedSum w y

theorem properWeight_nonneg (n : ℕ) : 0 ≤ properWeight n := by
  unfold properWeight
  split_ifs
  · exact le_rfl
  · exact ArithmeticFunction.vonMangoldt_nonneg

theorem weightedSum_nonneg (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (x : ℝ) :
    0 ≤ weightedSum w x := by
  exact sum_nonneg (fun _ _ => hw _)

theorem weightedSum_mono (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) : Monotone (weightedSum w) := by
  intro x y hxy
  apply sum_le_sum_of_subset_of_nonneg
  · exact Finset.Ioc_subset_Ioc_right (Nat.floor_mono hxy)
  · exact fun n _ _ => hw n

theorem window_nonneg (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) {δ y : ℝ}
    (hδ : 0 ≤ δ) (hy : 0 ≤ y) : 0 ≤ window w δ y := by
  apply sub_nonneg.mpr
  apply weightedSum_mono w hw
  nlinarith only [mul_nonneg hδ hy]

theorem window_intervalIntegrable (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (δ a b : ℝ)
    (hδ : 0 ≤ δ) : IntervalIntegrable (window w δ) volume a b := by
  have hmono : Monotone (fun y => weightedSum w ((1 + δ) * y)) :=
    (weightedSum_mono w hw).comp (fun _ _ h => mul_le_mul_of_nonneg_left h (by linarith))
  exact hmono.intervalIntegrable.sub (weightedSum_mono w hw).intervalIntegrable

theorem window_sq_intervalIntegrable (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) {X δ : ℝ}
    (hδ : 0 ≤ δ) (hX : 1 ≤ X) : IntervalIntegrable (fun y => window w δ y ^ 2) volume 1 X := by
  have hmono := weightedSum_mono w hw
  let B := weightedSum w ((1 + δ) * X)
  have hmeas : Measurable (fun y => window w δ y ^ 2) := by
    exact ((hmono.measurable.comp (measurable_const.mul measurable_id)).sub
      hmono.measurable).pow_const 2
  apply (intervalIntegrable_const (c := B ^ 2)).mono_fun' hmeas.aestronglyMeasurable
  rw [Set.uIoc_of_le hX]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  have hy0 : 0 ≤ y := by linarith [hy.1]
  have hwin : window w δ y ≤ B := by
    unfold window
    have hm : weightedSum w ((1 + δ) * y) ≤ B :=
      hmono (mul_le_mul_of_nonneg_left hy.2 (by linarith))
    linarith only [hm, weightedSum_nonneg w hw y]
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (window_nonneg w hw hδ hy0) hwin _

theorem first_moment_le (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (X δ : ℝ)
    (hδ : 0 ≤ δ) (hX : 1 + δ ≤ X) :
    (∫ y in (1 : ℝ)..X, window w δ y) ≤ δ * X * weightedSum w ((1 + δ) * X) := by
  let c := 1 + δ
  let F := weightedSum w
  have hc : 1 ≤ c := by dsimp [c]; linarith
  have hc0 : 0 < c := by linarith
  have hx0 : 0 ≤ X := by linarith
  have hxx : X ≤ c * X := by nlinarith only [hc, mul_nonneg (sub_nonneg.mpr hc) hx0]
  have hfmono : Monotone F := weightedSum_mono w hw
  have hcomp : Monotone (fun y => F (c * y)) :=
    hfmono.comp (fun _ _ h => mul_le_mul_of_nonneg_left h hc0.le)
  have hi (a b : ℝ) : IntervalIntegrable F volume a b := hfmono.intervalIntegrable
  change (∫ y in (1 : ℝ)..X, F (c * y) - F y) ≤ δ * X * F (c * X)
  rw [intervalIntegral.integral_sub hcomp.intervalIntegrable (hi 1 X),
    intervalIntegral.integral_comp_mul_left _ hc0.ne', mul_one, smul_eq_mul]
  have hpositive : 0 ≤ ∫ y in c..c * X, F y :=
    intervalIntegral.integral_nonneg_of_forall (hX.trans hxx) (weightedSum_nonneg w hw)
  have hsmall : 0 ≤ ∫ y in (1 : ℝ)..c, F y :=
    intervalIntegral.integral_nonneg_of_forall hc (weightedSum_nonneg w hw)
  have hfac : c⁻¹ ≤ 1 := (inv_le_one₀ hc0).mpr hc
  have h₁ := intervalIntegral.integral_add_adjacent_intervals (hi 1 c) (hi c X)
  have h₂ := intervalIntegral.integral_add_adjacent_intervals (hi c X) (hi X (c * X))
  have h₃ := intervalIntegral.integral_mono_on hxx (hi X (c * X))
    (intervalIntegrable_const (c := F (c * X))) (fun y hy => hfmono hy.2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h₃
  have hgap : c * X - X = δ * X := by dsimp [c]; ring
  rw [hgap] at h₃
  linarith [mul_le_mul_of_nonneg_right hfac hpositive]

theorem W_eq_psi_sub_theta (x : ℝ) : W x = Chebyshev.psi x - Chebyshev.theta x := by
  unfold W weightedSum Chebyshev.psi Chebyshev.theta
  rw [Finset.sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  by_cases hn : n.Prime
  · simp [properWeight, hn, ArithmeticFunction.vonMangoldt_apply_prime hn]
  · simp [properWeight, hn]

end GoldbachProperPowersIntegral

namespace GoldbachProperPowerWindowGlobal

open Finset
open MeasureTheory
open scoped Interval
open GoldbachProperPowersIntegral

/-- The total von Mangoldt mass supported on nonprime prime powers. -/
noncomputable def mass (y : ℝ) : ℝ :=
  ∑ n ∈ (Ioc 0 ⌊y⌋₊).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n

private theorem log_two_mul_le_root {X : ℝ} (hX : (10 : ℝ) ^ 13 ≤ X) :
    Real.log (2 * X) ≤ X ^ (1 / 6 : ℝ) / 4 := by
  let A : ℝ := (10 : ℝ) ^ 13
  have hA : 0 < A := by positivity
  let z : ℝ := (X / A) ^ (1 / 6 : ℝ)
  have hRatio : 1 ≤ X / A := (le_div_iff₀ hA).2 (by simpa only [one_mul] using hX)
  have hz : 1 ≤ z := Real.one_le_rpow hRatio (by norm_num)
  have hzpow : z ^ (6 : ℕ) = X / A := by
    dsimp [z]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hAlog : Real.log (2 * A) ≤ 32 := by
    have hExp : (2 : ℝ) * A ≤ Real.exp 32 := by
      calc
        _ ≤ (8 / 3 : ℝ) ^ (32 : ℕ) := by norm_num [A]
        _ ≤ (Real.exp 1) ^ (32 : ℕ) := pow_le_pow_left₀ (by norm_num)
          (by linarith [Real.exp_one_gt_d9]) 32
        _ = _ := by rw [← Real.exp_nat_mul]; norm_num
    simpa only [Real.log_exp] using Real.log_le_log (by positivity : 0 < 2 * A) hExp
  have hZlog : Real.log (X / A) ≤ 6 * (z - 1) := by
    have hzPos : 0 < z := zero_lt_one.trans_le hz
    have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hzPos)
      (by norm_num : (0 : ℝ) ≤ 6)
    rw [← hzpow, Real.log_pow]
    simpa only [Nat.cast_ofNat] using h
  have hLog : Real.log (2 * X) = Real.log (2 * A) + Real.log (X / A) := by
    rw [← Real.log_mul (by positivity : 2 * A ≠ 0) (by linarith : X / A ≠ 0)]
    congr 1
    field_simp
  have hARoot : (128 : ℝ) ≤ A ^ (1 / 6 : ℝ) := by
    have h := (Real.le_rpow_inv_iff_of_pos (by norm_num : (0 : ℝ) ≤ 128)
      hA.le (by norm_num : (0 : ℝ) < 6)).2
      (show (128 : ℝ) ^ (6 : ℝ) ≤ A by norm_num [A, Real.rpow_ofNat])
    norm_num at h ⊢
    exact h
  have hRoot : X ^ (1 / 6 : ℝ) = A ^ (1 / 6 : ℝ) * z := by
    have hXProd : X = A * (X / A) := by field_simp
    nth_rw 1 [hXProd]
    rw [Real.mul_rpow hA.le (by positivity)]
  calc
    _ = Real.log (2 * A) + Real.log (X / A) := hLog
    _ ≤ 32 + 6 * (z - 1) := by gcongr
    _ ≤ 32 * z := by linarith only [hz]
    _ ≤ X ^ (1 / 6 : ℝ) / 4 := by
      have h := mul_le_mul_of_nonneg_right hARoot (by positivity : 0 ≤ z)
      linarith only [hRoot, h]

/-- The global nonprime power mass up to the right endpoint of a small relative window. -/
theorem mass_le_five_sqrt {X Y : ℝ} (hX : (10 : ℝ) ^ 13 ≤ X)
    (hXY : X ≤ Y) (hY : Y ≤ 2 * X) : mass Y ≤ 5 * Real.sqrt X := by
  have hXpos : 0 < X := by positivity
  have hY2 : 2 ≤ Y := by linarith
  have hYpos : 0 < Y := by linarith
  have hBound := (Conjectures.Goldbach.ExplicitPsiSubTheta_aux.bound hY2).2
  have hMass : mass Y = Chebyshev.psi Y - Chebyshev.theta Y :=
    (Chebyshev.psi_sub_theta_eq_sum_not_prime Y).symm
  have hLogFour : Real.log (4 : ℝ) ≤ 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    have he := Real.log_pow (2 : ℝ) 2
    norm_num at he
    linarith
  have hRootY : Real.sqrt Y ≤ 2 * Real.sqrt X := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · rw [mul_pow, Real.sq_sqrt hXpos.le]
      linarith
  have hSquare : Real.log 4 * Real.sqrt Y ≤ 4 * Real.sqrt X := by
    have hs := mul_le_mul_of_nonneg_right hLogFour (Real.sqrt_nonneg Y)
    linarith
  have hLog : Real.log Y ≤ X ^ (1 / 6 : ℝ) / 4 :=
    (Real.log_le_log hYpos hY).trans (log_two_mul_le_root hX)
  have hCubeY : Y ^ (1 / 3 : ℝ) ≤ 2 * X ^ (1 / 3 : ℝ) := by
    have hTwo : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
      calc
        _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = _ := Real.rpow_one _
    calc
      _ ≤ (2 * X) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow hYpos.le hY (by norm_num)
      _ = (2 : ℝ) ^ (1 / 3 : ℝ) * X ^ (1 / 3 : ℝ) := Real.mul_rpow (by norm_num) hXpos.le
      _ ≤ _ := mul_le_mul_of_nonneg_right hTwo (by positivity)
  have hCube : 2 * Y ^ (1 / 3 : ℝ) * Real.log Y ≤ Real.sqrt X := by
    calc
      _ ≤ 2 * (2 * X ^ (1 / 3 : ℝ)) * (X ^ (1 / 6 : ℝ) / 4) := by
        have hL0 : 0 ≤ Real.log Y := Real.log_nonneg (by linarith)
        gcongr
      _ = X ^ (1 / 3 : ℝ) * X ^ (1 / 6 : ℝ) := by ring
      _ = _ := by
        rw [← Real.rpow_add hXpos, Real.sqrt_eq_rpow]
        norm_num
  rw [hMass]
  exact hBound.trans (by linarith only [hSquare, hCube])

/-- The logarithmic budget can be replaced by a uniform factor of twenty. -/
theorem log_relative_budget_ge_twenty {δ : ℝ} (hδ : 0 < δ)
    (hδsmall : δ ≤ 1 / (10 : ℝ) ^ 13) :
    20 ≤ Real.log ((20001 / 10000 : ℝ) / δ) := by
  have hLarge : (10 : ℝ) ^ 13 ≤ (20001 / 10000 : ℝ) / δ := by
    apply (le_div_iff₀ hδ).2
    have h := mul_le_mul_of_nonneg_left hδsmall (by positivity : 0 ≤ (10 : ℝ) ^ 13)
    norm_num at h
    norm_num
    linarith
  have hExp : Real.exp 20 ≤ (10 : ℝ) ^ 13 := by
    calc
      _ = Real.exp 1 ^ (20 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ (3 : ℝ) ^ (20 : ℕ) := pow_le_pow_left₀ (Real.exp_nonneg _) Real.exp_one_lt_three.le 20
      _ ≤ _ := by norm_num
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 20) (hExp.trans hLarge)

/-- A uniform window envelope and the integrated first moment give the frozen second moment. -/
theorem second_moment_of_window_bound (X δ : ℝ) (hX : (10 : ℝ) ^ 13 ≤ X)
    (hδ : 0 < δ) (hδsmall : δ ≤ 1 / (10 : ℝ) ^ 13)
    (hMax : ∀ x ∈ Set.Icc (1 : ℝ) X, window properWeight δ x ≤ Real.sqrt X / 1000) :
    (∫ x in (1 : ℝ)..X, (W ((1 + δ) * x) - W x) ^ 2) ≤
      (1 / 4000 : ℝ) * δ * Real.log ((20001 / 10000 : ℝ) / δ) * X ^ 2 := by
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 ≤ X := by linarith
  have hδ1 : δ ≤ 1 := hδsmall.trans (by norm_num)
  have hshort : 1 + δ ≤ X := by linarith
  let Y := (1 + δ) * X
  have hXY : X ≤ Y := by
    dsimp [Y]
    nlinarith only [mul_nonneg hδ.le hX0]
  have hY : Y ≤ 2 * X := by
    dsimp [Y]
    exact mul_le_mul_of_nonneg_right (by linarith) hX0
  have hWY : W Y ≤ 5 * Real.sqrt X := by
    rw [W_eq_psi_sub_theta, Chebyshev.psi_sub_theta_eq_sum_not_prime]
    exact mass_le_five_sqrt hX hXY hY
  let B := Real.sqrt X / 1000
  have hB : 0 ≤ B := by positivity
  have hLin := window_intervalIntegrable properWeight properWeight_nonneg δ 1 X hδ.le
  have hSq := window_sq_intervalIntegrable properWeight properWeight_nonneg hδ.le hX1
  have hLog := log_relative_budget_ge_twenty hδ hδsmall
  change (∫ x in (1 : ℝ)..X, window properWeight δ x ^ 2) ≤ _
  calc
    _ ≤ ∫ x in (1 : ℝ)..X, B * window properWeight δ x := by
      refine intervalIntegral.integral_mono_on hX1 hSq (hLin.const_mul B) ?_
      intro x hx
      have hx0 : 0 ≤ x := zero_le_one.trans hx.1
      have hNonneg := window_nonneg properWeight properWeight_nonneg hδ.le hx0
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (hMax x hx) hNonneg
    _ = B * (∫ x in (1 : ℝ)..X, window properWeight δ x) :=
      intervalIntegral.integral_const_mul _ _
    _ ≤ B * (δ * X * W Y) := mul_le_mul_of_nonneg_left
      (first_moment_le properWeight properWeight_nonneg X δ hδ.le hshort) hB
    _ ≤ B * (δ * X * (5 * Real.sqrt X)) := by
      gcongr
    _ = δ * X ^ 2 / 200 := by
      dsimp [B]
      calc
        _ = δ * X * (Real.sqrt X) ^ 2 / 200 := by ring
        _ = _ := by rw [Real.sq_sqrt hX0]; ring
    _ = ((1 / 4000 : ℝ) * δ * X ^ 2) * 20 := by ring
    _ ≤ ((1 / 4000 : ℝ) * δ * X ^ 2) * Real.log ((20001 / 10000 : ℝ) / δ) :=
      mul_le_mul_of_nonneg_left hLog (by positivity)
    _ = _ := by ring

end GoldbachProperPowerWindowGlobal

namespace GoldbachProperPowerWindowDecomposition

open Finset GoldbachProperPowersIntegral
open scoped BigOperators

noncomputable def bases (X δ x : ℝ) (k : ℕ) : Finset ℕ :=
  (Finset.range (⌊2 * X⌋₊ + 1)).filter fun p =>
    p.Prime ∧ x < (p : ℝ) ^ k ∧ (p : ℝ) ^ k ≤ (1 + δ) * x

private noncomputable def basesLe (X y : ℝ) (k : ℕ) : Finset ℕ :=
  (Finset.range (⌊2 * X⌋₊ + 1)).filter fun p => p.Prime ∧ (p : ℝ) ^ k ≤ y

private theorem theta_rpow_eq_sum_basesLe {X y : ℝ} (hy : 0 ≤ y) (hyX : y ≤ 2 * X)
    {k : ℕ} (hk : 0 < k) :
    Chebyshev.theta (y ^ (1 / (k : ℝ))) = ∑ p ∈ basesLe X y k, Real.log (p : ℝ) := by
  rw [Chebyshev.theta_eq_sum_Icc]
  apply sum_congr _ (fun _ _ => rfl)
  ext p
  have hpow : (p : ℝ) ≤ y ^ (1 / (k : ℝ)) ↔ (p : ℝ) ^ k ≤ y := by
    rw [one_div, Real.le_rpow_inv_iff_of_pos (Nat.cast_nonneg _) hy (by exact_mod_cast hk),
      Real.rpow_natCast]
  simp only [basesLe, Finset.mem_filter, Finset.mem_Icc, zero_le, true_and, Finset.mem_range,
    Nat.lt_succ_iff, Nat.le_floor_iff (Real.rpow_nonneg hy _), hpow]
  constructor
  · rintro ⟨hpy, hp⟩
    refine ⟨Nat.le_floor ?_, hp, hpy⟩
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
    exact (le_self_pow₀ hp1 hk.ne').trans (hpy.trans hyX)
  · rintro ⟨_, hp, hpy⟩
    exact ⟨hpy, hp⟩

theorem theta_sub_theta_eq_sum_bases {X δ x : ℝ} (hx : 0 ≤ x) (hδ : 0 ≤ δ)
    (hupper : (1 + δ) * x ≤ 2 * X) {k : ℕ} (hk : 0 < k) :
    Chebyshev.theta (((1 + δ) * x) ^ (1 / (k : ℝ))) -
      Chebyshev.theta (x ^ (1 / (k : ℝ))) = ∑ p ∈ bases X δ x k, Real.log (p : ℝ) := by
  have hlarge : x ≤ (1 + δ) * x := by nlinarith only [mul_nonneg hδ hx]
  rw [theta_rpow_eq_sum_basesLe (hx.trans hlarge) hupper hk,
    theta_rpow_eq_sum_basesLe hx (hlarge.trans hupper) hk]
  have hsub : basesLe X x k ⊆ basesLe X ((1 + δ) * x) k := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hr, hprime, hpow⟩
    exact Finset.mem_filter.mpr ⟨hr, hprime, hpow.trans hlarge⟩
  have hdiff : basesLe X ((1 + δ) * x) k \ basesLe X x k = bases X δ x k := by
    ext p
    simp only [basesLe, bases, Finset.mem_sdiff, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hr, hp, hlarge⟩, hout⟩
      exact ⟨hr, hp, lt_of_not_ge (fun hle => hout ⟨hr, hp, hle⟩), hlarge⟩
    · rintro ⟨hr, hp, hlt, hlarge⟩
      exact ⟨⟨hr, hp, hlarge⟩, fun h => not_le_of_gt hlt h.2.2⟩
  have hh := Finset.sum_sdiff (f := fun p : ℕ => Real.log (p : ℝ)) hsub
  rw [hdiff] at hh
  linarith only [hh]

private theorem natFloor_log_ratio {z : ℝ} (hz : 1 ≤ z) :
    ⌊Real.log z / Real.log 2⌋₊ = Nat.log 2 ⌊z⌋₊ := by
  have hlog : 0 ≤ Real.logb 2 z := Real.logb_nonneg (by norm_num) hz
  apply Nat.cast_injective (R := ℤ)
  change (⌊Real.logb 2 z⌋₊ : ℤ) = _
  rw [Int.natCast_floor_eq_floor hlog]
  change ⌊Real.logb ((2 : ℕ) : ℝ) z⌋ = _
  exact (Real.floor_logb_natCast (b := 2) (by linarith)).trans
    (Int.log_of_one_le_right 2 hz)

private theorem W_eq_sum_exponents {z U : ℝ} (hz : 1 ≤ z) (hzU : z ≤ U)
    (hK : 1 ≤ Nat.log 2 ⌊U⌋₊) :
    W z = ∑ k ∈ Finset.Icc 2 (Nat.log 2 ⌊U⌋₊), Chebyshev.theta (z ^ (1 / (k : ℝ))) := by
  let K := Nat.log 2 ⌊U⌋₊
  have hcut : ⌊Real.log z / Real.log 2⌋₊ ≤ K := by
    rw [natFloor_log_ratio hz]
    exact Nat.log_mono_right (Nat.floor_mono hzU)
  rw [W_eq_psi_sub_theta, Chebyshev.psi_eq_sum_theta' (by linarith) hcut]
  have hsplit := Finset.add_sum_Ioc_eq_sum_Icc
    (f := fun k : ℕ => Chebyshev.theta (z ^ (1 / (k : ℝ)))) hK
  rw [← Finset.Icc_succ_left_eq_Ioc 1 K] at hsplit
  simp only [Nat.cast_one, div_self (one_ne_zero : (1 : ℝ) ≠ 0), Real.rpow_one] at hsplit
  rw [← hsplit, add_sub_cancel_left]
  rfl

theorem window_decomposition (X δ x : ℝ) (hX : (10 : ℝ) ^ 13 ≤ X) (hx : 1 ≤ x)
    (hxX : x ≤ X) (hδ : 0 ≤ δ) (hδmax : δ ≤ 1 / (10 : ℝ) ^ 13) :
    window properWeight δ x = (∑ p ∈ bases X δ x 2, Real.log (p : ℝ)) +
      ∑ k ∈ Finset.Icc 3 (Nat.log 2 ⌊2 * X⌋₊), ∑ p ∈ bases X δ x k, Real.log (p : ℝ) := by
  let K := Nat.log 2 ⌊2 * X⌋₊
  have hδ1 : δ ≤ 1 := hδmax.trans (by norm_num)
  have hxgrow : x ≤ (1 + δ) * x := by
    nlinarith only [mul_nonneg hδ (by linarith : 0 ≤ x)]
  have hupper : (1 + δ) * x ≤ 2 * X := by
    calc
      _ ≤ 2 * x := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ ≤ _ := by linarith
  have hfloor : 4 ≤ ⌊2 * X⌋₊ := by apply Nat.le_floor; norm_num at hX ⊢; linarith
  have hK2 : 2 ≤ K := (Nat.le_log_iff_pow_le (by decide : 1 < 2)
    (by omega : ⌊2 * X⌋₊ ≠ 0)).2 (by simpa using hfloor)
  change W ((1 + δ) * x) - W x = _
  rw [W_eq_sum_exponents (hx.trans hxgrow) hupper (by omega),
    W_eq_sum_exponents hx (hxgrow.trans hupper) (by omega), ← sum_sub_distrib]
  calc
    _ = ∑ k ∈ Finset.Icc 2 K, ∑ p ∈ bases X δ x k, Real.log (p : ℝ) := by
      apply sum_congr rfl
      intro k hk
      exact theta_sub_theta_eq_sum_bases (by linarith) hδ hupper
        (zero_lt_two.trans_le (Finset.mem_Icc.mp hk).1)
    _ = _ := by
      have hsplit := Finset.add_sum_Ioc_eq_sum_Icc
        (f := fun k => ∑ p ∈ bases X δ x k, Real.log (p : ℝ)) hK2
      rw [← Finset.Icc_succ_left_eq_Ioc 2 K] at hsplit
      exact hsplit.symm

end GoldbachProperPowerWindowDecomposition

namespace GoldbachProperPowerSquaresShort

open Finset

private theorem log_choose_le {n k : ℕ} (hk : k ≤ n) :
    Real.log (n.choose k : ℝ) ≤ (n : ℝ) / 1000000 + 54 * (k : ℝ) := by
  let b : ℝ := 1 / 1000000
  have hb : 0 < b := by dsimp [b]; norm_num
  have hc : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  have hterm : b ^ k * (n.choose k : ℝ) ≤ (1 + b) ^ n := by
    rw [add_comm 1 b, add_pow]
    simpa only [one_pow, mul_one] using
      (single_le_sum (f := fun j => b ^ j * (1 : ℝ) ^ (n - j) * (n.choose j : ℝ))
        (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hk)))
  have hlog := Real.log_le_log (by positivity) hterm
  rw [Real.log_mul (pow_ne_zero _ hb.ne') hc.ne', Real.log_pow, Real.log_pow] at hlog
  have hlog_b : Real.log b = -Real.log (1000000 : ℝ) := by
    dsimp [b]
    rw [one_div, Real.log_inv]
  rw [hlog_b] at hlog
  have hpositive : 0 < 1 + b := by positivity
  have hlog_one_add : Real.log (1 + b) ≤ b := by
    linarith only [Real.log_le_sub_one_of_pos hpositive]
  have hlog_million : Real.log (1000000 : ℝ) ≤ 54 := by
    have hlog_ten : Real.log (10 : ℝ) ≤ 9 := by
      simpa only [show (10 : ℝ) - 1 = 9 by norm_num] using
        (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10))
    rw [show (1000000 : ℝ) = (10 : ℝ) ^ 6 by norm_num, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [hlog_ten]
  have hUpper := mul_le_mul_of_nonneg_left hlog_one_add (Nat.cast_nonneg n)
  have hLower := mul_le_mul_of_nonneg_left hlog_million (Nat.cast_nonneg k)
  rw [mul_neg] at hlog
  calc
    _ ≤ (k : ℝ) * Real.log 1000000 + (n : ℝ) * Real.log (1 + b) := by linarith only [hlog]
    _ ≤ (k : ℝ) * 54 + (n : ℝ) * b := add_le_add hLower hUpper
    _ = _ := by dsimp [b]; ring

/-- The weight of the prime squares in a short multiplicative interval. -/
theorem sum_log_le {X δ x : ℝ} (hX : 10000000000000 ≤ X) (hδ₀ : 0 ≤ δ)
    (hδ : δ ≤ 1 / 10000000000000) (hx₁ : 1 ≤ x) (hxX : x ≤ X) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ x < (p : ℝ) ^ 2 ∧ (p : ℝ) ^ 2 ≤ (1 + δ) * x) :
    (∑ p ∈ P, Real.log (p : ℝ)) ≤ Real.sqrt X / 2000 := by
  let s := Real.sqrt X
  let v := Real.sqrt x
  let w := Real.sqrt ((1 + δ) * x)
  let m := ⌊v⌋₊
  let n := ⌊w⌋₊
  let k := n - m
  have hs : (2000000 : ℝ) ≤ s := Real.le_sqrt_of_sq_le (by linarith only [hX])
  have hv₀ : 0 ≤ v := Real.sqrt_nonneg _
  have hv₁ : 1 ≤ v := Real.le_sqrt_of_sq_le (by linarith only [hx₁])
  have hv_s : v ≤ s := Real.sqrt_le_sqrt hxX
  have hw₀ : 0 ≤ w := Real.sqrt_nonneg _
  have hδ_half : δ ≤ 1 / 2 := by linarith only [hδ]
  have hw_bound : w ≤ (1 + δ) * v := by
    dsimp [w, v]
    rw [Real.sqrt_mul (by positivity : 0 ≤ 1 + δ)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_self_iff.mpr (Or.inr (by linarith only [hδ₀])))
      (Real.sqrt_nonneg x)
  have hv_w : v ≤ w := Real.sqrt_le_sqrt (by
    nlinarith only [mul_nonneg hδ₀ (show 0 ≤ x by linarith only [hx₁])])
  have hmn : m ≤ n := Nat.floor_mono hv_w
  have hm_floor : (m : ℝ) ≤ v := Nat.floor_le hv₀
  have hm_near : v < (m : ℝ) + 1 := Nat.lt_floor_add_one v
  have hn_floor : (n : ℝ) ≤ w := Nat.floor_le hw₀
  have hm₁ : 1 ≤ m := Nat.le_floor (by simpa only [Nat.cast_one] using hv₁)
  have hm_real : (1 : ℝ) ≤ m := by exact_mod_cast hm₁
  have hExtra : δ * ((m : ℝ) + 1) ≤ (m : ℝ) := by
    calc
      _ ≤ (1 / 2 : ℝ) * ((m : ℝ) + 1) := mul_le_mul_of_nonneg_right hδ_half (by positivity)
      _ ≤ _ := by linarith only [hm_real]
  have hn_lt : (n : ℝ) < 2 * (m : ℝ) + 1 := by
    calc
      _ ≤ w := hn_floor
      _ ≤ (1 + δ) * v := hw_bound
      _ < (1 + δ) * ((m : ℝ) + 1) := mul_lt_mul_of_pos_left hm_near (by positivity)
      _ ≤ _ := by linarith only [hExtra]
  have hn_le : n ≤ 2 * m := by
    have hNat : n < 2 * m + 1 := by exact_mod_cast hn_lt
    omega
  have hkm : k ≤ m := by dsimp [k]; omega
  have hkn : k ≤ n := Nat.sub_le _ _
  have hnk : n - k = m := by dsimp [k]; omega
  have hn_s : (n : ℝ) ≤ 2 * s := by
    calc
      _ ≤ (1 + δ) * v := hn_floor.trans hw_bound
      _ ≤ 2 * v := mul_le_mul_of_nonneg_right (by linarith only [hδ_half]) hv₀
      _ ≤ _ := mul_le_mul_of_nonneg_left hv_s (by norm_num)
  have hδ_v : δ * v ≤ s / 2000000 := by
    calc
      _ ≤ (1 / 2000000 : ℝ) * v := mul_le_mul_of_nonneg_right (by linarith only [hδ]) hv₀
      _ ≤ (1 / 2000000 : ℝ) * s := mul_le_mul_of_nonneg_left hv_s (by norm_num)
      _ = _ := by ring
  have hk_s : (k : ℝ) ≤ s / 1000000 := by
    have hk_eq : (k : ℝ) = (n : ℝ) - (m : ℝ) := by dsimp [k]; exact Nat.cast_sub hmn
    linarith only [hk_eq, hn_floor, hw_bound, hm_near, hδ_v, hs]
  have hsubset : P ⊆ (n.choose k).primeFactors := by
    intro p hp
    obtain ⟨hPrime, hlow, hhigh⟩ := hP p hp
    have hp₀ : (0 : ℝ) < p := by exact_mod_cast hPrime.pos
    have hp_v : v < (p : ℝ) := (Real.sqrt_lt' hp₀).2 hlow
    have hp_m : m < p := by exact_mod_cast hm_floor.trans_lt hp_v
    have hp_n : p ≤ n := Nat.le_floor (Real.le_sqrt_of_sq_le hhigh)
    exact Nat.mem_primeFactors.mpr ⟨hPrime,
      hPrime.dvd_choose (hkm.trans_lt hp_m) (by simpa only [hnk] using hp_m) hp_n,
      Nat.choose_ne_zero hkn⟩
  have hDiv : (∏ p ∈ P, p) ∣ n.choose k :=
    (prod_dvd_prod_of_subset _ _ _ hsubset).trans (Nat.prod_primeFactors_dvd _)
  have hChoose : (∏ p ∈ P, (p : ℝ)) ≤ (n.choose k : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd (Nat.choose_pos hkn) hDiv
  have hPos (p : ℕ) (hp : p ∈ P) : (0 : ℝ) < p := by exact_mod_cast (hP p hp).1.pos
  calc
    _ = Real.log (∏ p ∈ P, (p : ℝ)) := (Real.log_prod fun p hp => (hPos p hp).ne').symm
    _ ≤ Real.log (n.choose k : ℝ) := Real.log_le_log (prod_pos hPos) hChoose
    _ ≤ (n : ℝ) / 1000000 + 54 * (k : ℝ) := log_choose_le hkn
    _ ≤ _ := by linarith only [hn_s, hk_s, hs]

/-- The square contribution with the common finite range used for all proper powers. -/
theorem sum_log_range_le {X δ x : ℝ} (hX : 10000000000000 ≤ X) (hδ₀ : 0 ≤ δ)
    (hδ : δ ≤ 1 / 10000000000000) (hx₁ : 1 ≤ x) (hxX : x ≤ X) :
    (∑ p ∈ (range (⌊2 * X⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ x < (p : ℝ) ^ 2 ∧ (p : ℝ) ^ 2 ≤ (1 + δ) * x),
      Real.log (p : ℝ)) ≤ Real.sqrt X / 2000 := by
  exact sum_log_le hX hδ₀ hδ hx₁ hxX _ (fun _ hp => (mem_filter.mp hp).2)

end GoldbachProperPowerSquaresShort

namespace GoldbachHigherPrimePowersShort

open Finset

private theorem card_interval_le {S : Finset ℕ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hS : ∀ p ∈ S, a < (p : ℝ) ∧ (p : ℝ) ≤ b) :
    (S.card : ℝ) ≤ b - a + 1 := by
  have hb : 0 ≤ b := ha.trans hab
  have hsub : S ⊆ Icc (⌊a⌋₊ + 1) ⌊b⌋₊ := by
    intro p hp
    obtain ⟨hap, hpb⟩ := hS p hp
    exact mem_Icc.mpr ⟨Nat.lt_iff_add_one_le.mp ((Nat.floor_lt ha).mpr hap),
      (Nat.le_floor_iff hb).mpr hpb⟩
  have hcard := card_le_card hsub
  rw [Nat.card_Icc] at hcard
  have hcard' : S.card ≤ ⌊b⌋₊ - ⌊a⌋₊ := by omega
  have hfloor : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_mono hab
  have hreal : (S.card : ℝ) ≤ (((⌊b⌋₊ - ⌊a⌋₊ : ℕ)) : ℝ) :=
    Nat.cast_le.mpr hcard'
  rw [Nat.cast_sub hfloor] at hreal
  linarith only [hreal, Nat.floor_le hb, Nat.lt_floor_add_one a]

/-- For each exponent at least three, count all possible integral bases in
the short root interval. The bases need not be prime for this estimate. -/
theorem power_band_card_le {X δ x : ℝ} (hδ0 : 0 ≤ δ) (hx : 1 ≤ x) (hxX : x ≤ X)
    {k : ℕ} (hk : 3 ≤ k) {S : Finset ℕ}
    (hS : ∀ p ∈ S, x < (p : ℝ) ^ k ∧ (p : ℝ) ^ k ≤ (1 + δ) * x) :
    (S.card : ℝ) ≤ δ * X ^ (1 / 3 : ℝ) + 1 := by
  let e : ℝ := (k : ℝ)⁻¹
  let a := x ^ e
  let b := ((1 + δ) * x) ^ e
  have hk0 : 0 < k := by omega
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  have he0 : 0 < e := inv_pos.mpr hkR
  have he3 : e ≤ (1 / 3 : ℝ) := by
    have h3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
    simpa only [e, one_div] using (inv_le_inv₀ hkR (by norm_num : (0 : ℝ) < 3)).2 h3
  have he1 : e ≤ 1 := he3.trans (by norm_num)
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hX0 : 0 ≤ X := hx0.trans hxX
  have hX1 : 1 ≤ X := hx.trans hxX
  have ha0 : 0 ≤ a := Real.rpow_nonneg hx0 e
  have hxmul : x ≤ (1 + δ) * x := by nlinarith only [mul_nonneg hδ0 hx0]
  have hab : a ≤ b := Real.rpow_le_rpow hx0 hxmul he0.le
  have hRoot (p : ℕ) : ((p : ℝ) ^ k) ^ e = (p : ℝ) :=
    Real.pow_rpow_inv_natCast (Nat.cast_nonneg p) hk0.ne'
  have hInterval : ∀ p ∈ S, a < (p : ℝ) ∧ (p : ℝ) ≤ b := by
    intro p hp
    obtain ⟨hlo, hhi⟩ := hS p hp
    constructor
    · rw [← hRoot p]
      exact Real.rpow_lt_rpow hx0 hlo he0
    · rw [← hRoot p]
      exact Real.rpow_le_rpow (by positivity) hhi he0.le
  have ha3 : a ≤ X ^ (1 / 3 : ℝ) :=
    (Real.rpow_le_rpow hx0 hxX he0.le).trans (Real.rpow_le_rpow_of_exponent_le hX1 he3)
  have hcut : (1 + δ) ^ e ≤ 1 + δ := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hδ0] : 1 ≤ 1 + δ) he1
  have hwidth : b - a ≤ δ * X ^ (1 / 3 : ℝ) := by
    calc
      _ = (1 + δ) ^ e * a - a := by
        unfold b a
        rw [Real.mul_rpow (by linarith only [hδ0]) hx0]
      _ ≤ (1 + δ) * a - a := sub_le_sub_right (mul_le_mul_of_nonneg_right hcut ha0) _
      _ = δ * a := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ha3 hδ0
  exact (card_interval_le ha0 hab hInterval).trans (add_le_add hwidth le_rfl)

/-- The logarithmic factors in the short higher-prime-power count fit
within the explicit square-root allowance. -/
theorem numerical_budget {X δ : ℝ} (hX : (10 : ℝ) ^ 13 ≤ X)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / (10 : ℝ) ^ 13) :
    (2 / 3 : ℝ) * Real.log (2 * X) ^ 2 * (δ * X ^ (1 / 3 : ℝ) + 1) ≤
      Real.sqrt X / 2000 := by
  let Y : ℝ := (10 : ℝ) ^ 13
  let r := X / Y
  have hY : 0 < Y := by norm_num [Y]
  have hX0 : 0 < X := hY.trans_le hX
  have hX1 : 1 ≤ X := (by norm_num : (1 : ℝ) ≤ (10 : ℝ) ^ 13).trans hX
  have hr1 : 1 ≤ r := (le_div_iff₀ hY).mpr (by simpa only [one_mul] using hX)
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hrX : r ≤ X := div_le_self hX0.le (by norm_num [Y])
  have hYr : Y * r = X := by
    dsimp [r]
    field_simp [hY.ne']
  have hexp32 : 2 * Y ≤ Real.exp 32 := by
    have he : (8 / 3 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8 / 3) he 32
    have heq : Real.exp 32 = Real.exp 1 ^ (32 : ℕ) := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [heq]
    exact (by norm_num [Y] : 2 * Y ≤ (8 / 3 : ℝ) ^ 32).trans hp
  have hlogY : Real.log (2 * Y) ≤ 32 := by
    have h := Real.log_le_log (show 0 < 2 * Y by positivity) hexp32
    simpa only [Real.log_exp] using h
  have hlog0 : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith only [hX1])
  have hlog : Real.log (2 * X) ≤ 32 * r ^ (1 / 32 : ℝ) := by
    have hs : 32 + Real.log r ≤ 32 * r ^ (1 / 32 : ℝ) := by
      rw [Real.rpow_def_of_pos hr0, show Real.log r * (1 / 32 : ℝ) = Real.log r / 32 by ring]
      linarith only [Real.add_one_le_exp (Real.log r / 32)]
    calc
      _ = Real.log (2 * Y) + Real.log r := by
        rw [← Real.log_mul (show 2 * Y ≠ 0 by positivity) hr0.ne', mul_assoc, hYr]
      _ ≤ 32 + Real.log r := add_le_add hlogY le_rfl
      _ ≤ _ := hs
  have hlogSq : Real.log (2 * X) ^ 2 ≤ 1024 * r ^ (1 / 16 : ℝ) := by
    calc
      _ ≤ (32 * r ^ (1 / 32 : ℝ)) ^ 2 := pow_le_pow_left₀ hlog0 hlog 2
      _ = _ := by
        rw [mul_pow, sq (r ^ (1 / 32 : ℝ)), ← Real.rpow_add hr0]
        norm_num
  have hconstant : r ^ (1 / 16 : ℝ) ≤ Real.sqrt X / 3000000 := by
    have hYroot : (3000000 : ℝ) ≤ Real.sqrt Y :=
      Real.le_sqrt_of_sq_le (by norm_num [Y])
    have hS : Real.sqrt X = Real.sqrt Y * Real.sqrt r := by
      rw [← hYr, Real.sqrt_mul hY.le]
    calc
      _ ≤ r ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
      _ = Real.sqrt r := (Real.sqrt_eq_rpow _).symm
      _ ≤ _ := by
        apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 3000000)).2
        rw [hS, mul_comm (Real.sqrt r) 3000000]
        exact mul_le_mul_of_nonneg_right hYroot (Real.sqrt_nonneg _)
  have hcubic : X ^ (1 / 3 : ℝ) * r ^ (1 / 16 : ℝ) ≤ Real.sqrt X := by
    calc
      _ ≤ X ^ (1 / 3 : ℝ) * X ^ (1 / 16 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr0.le hrX (by norm_num)) (by positivity)
      _ = X ^ (19 / 48 : ℝ) := by rw [← Real.rpow_add hX0]; norm_num
      _ ≤ X ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
      _ = Real.sqrt X := (Real.sqrt_eq_rpow _).symm
  have hscaled : δ * (X ^ (1 / 3 : ℝ) * r ^ (1 / 16 : ℝ)) ≤
      (1 / Y) * Real.sqrt X :=
    mul_le_mul hδ hcubic (by positivity) (by positivity)
  calc
    _ ≤ (2 / 3 : ℝ) * (1024 * r ^ (1 / 16 : ℝ)) * (δ * X ^ (1 / 3 : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogSq (by norm_num))
        (by positivity)
    _ = (2048 / 3 : ℝ) *
        (δ * (X ^ (1 / 3 : ℝ) * r ^ (1 / 16 : ℝ)) + r ^ (1 / 16 : ℝ)) := by ring
    _ ≤ (2048 / 3 : ℝ) * ((1 / Y) * Real.sqrt X + Real.sqrt X / 3000000) :=
      mul_le_mul_of_nonneg_left (add_le_add hscaled hconstant) (by norm_num)
    _ ≤ _ := by
      norm_num [Y]
      linarith only [Real.sqrt_nonneg X]

/-- Prime bases whose k-th powers fall in the short interval. -/
noncomputable def baseBand (X δ x : ℝ) (k : ℕ) : Finset ℕ :=
  (range (⌊2 * X⌋₊ + 1)).filter (fun p =>
    Nat.Prime p ∧ x < (p : ℝ) ^ k ∧ (p : ℝ) ^ k ≤ (1 + δ) * x)

private theorem log_ambient_exponents_le {X : ℝ} (hX : 1 ≤ X) :
    (Nat.log 2 ⌊2 * X⌋₊ : ℝ) ≤ 2 * Real.log (2 * X) := by
  have hX0 : 0 ≤ 2 * X := by linarith
  have hfloor : 1 ≤ ⌊2 * X⌋₊ := (Nat.one_le_floor_iff _).mpr (by linarith)
  have hpow : (2 : ℝ) ^ (Nat.log 2 ⌊2 * X⌋₊) ≤ (⌊2 * X⌋₊ : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (show (⌊2 * X⌋₊ : ℕ) ≠ 0 by omega)
  have hlog := Real.log_le_log
    (show 0 < (2 : ℝ) ^ (Nat.log 2 ⌊2 * X⌋₊) by positivity)
    (hpow.trans (Nat.floor_le hX0))
  rw [Real.log_pow] at hlog
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hm := mul_le_mul_of_nonneg_left hlog2
    (show (0 : ℝ) ≤ (Nat.log 2 ⌊2 * X⌋₊ : ℝ) by positivity)
  linarith only [hlog, hm]

/-- Higher prime powers in a short multiplicative interval contribute less
than the fixed square-root budget. -/
theorem higher_prime_powers_le {X δ x : ℝ} (hX : (10 : ℝ) ^ 13 ≤ X)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / (10 : ℝ) ^ 13) (hx : 1 ≤ x) (hxX : x ≤ X) :
    (∑ k ∈ Finset.Icc 3 (Nat.log 2 ⌊2 * X⌋₊),
      ∑ p ∈ baseBand X δ x k, Real.log (p : ℝ)) ≤ Real.sqrt X / 2000 := by
  let K := Nat.log 2 ⌊2 * X⌋₊
  let L := Real.log (2 * X)
  let A := δ * X ^ (1 / 3 : ℝ) + 1
  change (∑ k ∈ Finset.Icc 3 K, ∑ p ∈ baseBand X δ x k, Real.log (p : ℝ)) ≤ _
  have hX1 : 1 ≤ X := hx.trans hxX
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith only [hX1])
  have hA0 : 0 ≤ A := by
    dsimp only [A]
    positivity
  have hδ1 : δ ≤ 1 := hδ.trans (by norm_num)
  have hcap : (1 + δ) * x ≤ 2 * X :=
    mul_le_mul (by linarith only [hδ1]) hxX (zero_le_one.trans hx) (by norm_num)
  have hcount : ((Finset.Icc 3 K).card : ℝ) ≤ 2 * L := by
    have hn : (Finset.Icc 3 K).card ≤ K := by rw [Nat.card_Icc]; omega
    exact (show ((Finset.Icc 3 K).card : ℝ) ≤ K by exact_mod_cast hn).trans
      (log_ambient_exponents_le hX1)
  have hinner (k : ℕ) (hk : 3 ≤ k) :
      (∑ p ∈ baseBand X δ x k, Real.log (p : ℝ)) ≤ A * (L / 3) := by
    let S := baseBand X δ x k
    have hcard : (S.card : ℝ) ≤ A :=
      power_band_card_le hδ0 hx hxX hk (fun p hp => (mem_filter.mp hp).2.2)
    have hpoint : ∀ p ∈ S, Real.log (p : ℝ) ≤ L / 3 := by
      intro p hp
      obtain ⟨hprime, _, hpow⟩ := (mem_filter.mp hp).2
      have hpR : (0 : ℝ) < p := by exact_mod_cast hprime.pos
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hprime.one_lt.le
      have hL := Real.log_le_log (pow_pos hpR k) (hpow.trans hcap)
      rw [Real.log_pow] at hL
      have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk
      have hm := mul_le_mul_of_nonneg_right hkR (Real.log_nonneg hp1)
      change Real.log (p : ℝ) ≤ Real.log (2 * X) / 3
      linarith only [hL, hm]
    calc
      _ ≤ ∑ _ ∈ S, L / 3 := sum_le_sum hpoint
      _ = (S.card : ℝ) * (L / 3) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)
  calc
    _ ≤ ∑ _ ∈ Finset.Icc 3 K, A * (L / 3) :=
      sum_le_sum (fun k hk => hinner k (mem_Icc.mp hk).1)
    _ = ((Finset.Icc 3 K).card : ℝ) * (A * (L / 3)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (2 * L) * (A * (L / 3)) := mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = (2 / 3 : ℝ) * Real.log (2 * X) ^ 2 * (δ * X ^ (1 / 3 : ℝ) + 1) := by
      dsimp only [A, L]
      ring
    _ ≤ _ := numerical_budget hX hδ0 hδ

end GoldbachHigherPrimePowersShort

namespace GoldbachProperPowerWindowProof

open GoldbachProperPowersIntegral GoldbachProperPowerWindowGlobal
open MeasureTheory
open scoped Interval

theorem bound (X δ : ℝ) (hX : (10 : ℝ) ^ 13 ≤ X) (hδ : 0 < δ)
    (hδsmall : δ ≤ 1 / (10 : ℝ) ^ 13) :
    (∫ x in (1 : ℝ)..X, (mass ((1 + δ) * x) - mass x) ^ 2) ≤
      (1 / 4000 : ℝ) * δ * Real.log ((20001 / 10000 : ℝ) / δ) * X ^ 2 := by
  have hW (y : ℝ) : W y = mass y :=
    (W_eq_psi_sub_theta y).trans (Chebyshev.psi_sub_theta_eq_sum_not_prime y)
  simp_rw [← hW]
  apply second_moment_of_window_bound X δ hX hδ hδsmall
  intro x hx
  have hX' : (10000000000000 : ℝ) ≤ X := by norm_num at hX ⊢; exact hX
  have hδsmall' : δ ≤ 1 / (10000000000000 : ℝ) := by norm_num at hδsmall ⊢; exact hδsmall
  have hSq := GoldbachProperPowerSquaresShort.sum_log_range_le hX' hδ.le hδsmall' hx.1 hx.2
  have hHigh := GoldbachHigherPrimePowersShort.higher_prime_powers_le hX hδ.le hδsmall hx.1 hx.2
  rw [GoldbachProperPowerWindowDecomposition.window_decomposition X δ x hX hx.1 hx.2 hδ.le hδsmall]
  change (∑ p ∈ GoldbachHigherPrimePowersShort.baseBand X δ x 2, Real.log (p : ℝ)) +
    (∑ k ∈ Finset.Icc 3 (Nat.log 2 ⌊2 * X⌋₊),
      ∑ p ∈ GoldbachHigherPrimePowersShort.baseBand X δ x k, Real.log (p : ℝ)) ≤ _
  have hs : (∑ p ∈ GoldbachHigherPrimePowersShort.baseBand X δ x 2, Real.log (p : ℝ)) ≤
      Real.sqrt X / 2000 := hSq
  linarith only [hs, hHigh]

end GoldbachProperPowerWindowProof

theorem Conjectures.Cuts.Task2366ece6d7cdc1e33ebe00d4 :
    (∀ (x1 x2 : ℝ),   (10 : ℝ) ^ (13 : ℕ) ≤ x1 →     (0 : ℝ) < x2 →       x2 ≤ (1 : ℝ) / (10 : ℝ) ^ (13 : ℕ) →         (1 : ℝ) < x2 * x1 →           have x7 : ℝ → ℝ := fun (x7 : ℝ) => ∑ x8 ∈ Finset.Ioc (0 : ℕ) ⌊x7⌋₊ with ¬Nat.Prime x8, ArithmeticFunction.vonMangoldt x8;           ∫ (x8 : ℝ) in (1 : ℝ)..x1, (x7 (((1 : ℝ) + x2) * x8) - x7 x8) ^ (2 : ℕ) ≤ (1 / 4000 : ℝ) * x2 * Real.log ((20001 / 10000 : ℝ) / x2) * x1 ^ (2 : ℕ)) := by
  intro X δ hX hδ hδsmall _
  exact GoldbachProperPowerWindowProof.bound X δ hX hδ hδsmall
