import Goldbach.DoubleSieve5MeanAuxPrime
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.AbelSummation

/-! The quantitative principal reciprocal-prime comparison on real intervals. -/

namespace Goldbach.DS5Mean

open Finset MeasureTheory DS5Plan
open scoped Classical Interval

noncomputable section

private def chebyshevTheta (u : ℝ) : ℝ := ∑ n ∈ Icc 0 ⌊u⌋₊, logPrime n

private theorem theta_error (H : DirichletLZerosOnLine) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, ∀ u : ℝ, 3 ≤ u → u ≤ 2 * x X →
      |chebyshevTheta u - u| ≤ C * Real.sqrt u * L X ^ 2 := by
  obtain ⟨C, hC, hP⟩ := prime_prefix_bound H
  refine ⟨4 * C + 1, by positivity, ?_⟩
  intro X u hu huX
  let n := ⌊u⌋₊
  have hu₀ : 0 ≤ u := by linarith
  have hn : 3 ≤ n := (Nat.le_floor_iff hu₀).mpr (by simpa)
  have hnu : (n : ℝ) ≤ u := Nat.floor_le hu₀
  have hnY : n ≤ Y X := by
    apply (Nat.cast_le (α := ℝ)).mp
    simpa [Y, x, Nat.cast_mul] using hnu.trans huX
  have hL : L n ≤ L X + 1 := by
    have hnx : x n ≤ 2 * x X := hnu.trans huX
    have ht : 2 * x n ≤ 2 * (2 * x X) := by linarith
    have hn₀ : 0 < 2 * x n := by unfold x; positivity
    have hx₀ : 0 < 2 * x X := (Nat.cast_pos.mpr (by omega : 0 < n)).trans_le hnx
    have h := Real.log_le_log hn₀ ht
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hx₀.ne'] at h
    unfold L
    linarith [Real.log_two_lt_d9]
  have hs : Real.sqrt (x n) ≤ Real.sqrt u := Real.sqrt_le_sqrt hnu
  have hn₀ : 0 ≤ x n := Nat.cast_nonneg _
  have hL₀ := PowerSavingGap.one_le_L X
  have hl : L n ≤ 2 * L X := by linarith
  have hx : 1 ≤ Real.sqrt u := Real.one_le_sqrt.mpr (by linarith)
  have hf : |(n : ℝ) - u| ≤ 1 := by
    rw [abs_of_nonpos (sub_nonpos.mpr hnu)]
    linarith only [Nat.lt_floor_add_one u]
  have hθ : chebyshevTheta u = ∑ j ∈ Ioc 0 n, logPrime j := by
    unfold chebyshevTheta
    rw [← Ioc_insert_left (Nat.zero_le n), sum_insert (by simp [mem_Ioc])]
    simp [logPrime]
  have h := hP n n hn (by unfold Y; omega)
  have hm : C * Real.sqrt (x n) * L n ^ 2 ≤ 4 * C * Real.sqrt u * L X ^ 2 := by
    calc _ ≤ C * Real.sqrt u * (2 * L X) ^ 2 := by
           gcongr
           exact (PowerSavingGap.one_le_L n).trans' zero_le_one
         _ = _ := by ring
  have hb : 1 ≤ Real.sqrt u * L X ^ 2 :=
    one_le_mul_of_one_le_of_one_le hx (one_le_pow₀ hL₀)
  rw [hθ, show (∑ j ∈ Ioc 0 n, logPrime j) - u =
    ((∑ j ∈ Ioc 0 n, logPrime j) - n) + ((n : ℝ) - u) by ring]
  calc _ ≤ |(∑ j ∈ Ioc 0 n, logPrime j) - n| + |(n : ℝ) - u| := abs_add_le _ _
       _ ≤ 4 * C * Real.sqrt u * L X ^ 2 + Real.sqrt u * L X ^ 2 :=
         add_le_add (h.trans hm) (hf.trans hb)
       _ = _ := by ring

private def harmonicKernel (u : ℝ) : ℝ := u⁻¹ / Real.log u

private def harmonicDerivative (u : ℝ) : ℝ :=
  -((u ^ 2)⁻¹ / Real.log u + (u ^ 2)⁻¹ / Real.log u ^ 2)

private theorem harmonicKernel_hasDeriv {u : ℝ} (hu : 1 < u) :
    HasDerivAt harmonicKernel (harmonicDerivative u) u := by
  have h₀ := (zero_lt_one.trans hu).ne'
  have h₁ := (Real.log_pos hu).ne'
  have he : harmonicDerivative u =
      (-(u ^ 2)⁻¹ * Real.log u - u⁻¹ * u⁻¹) / Real.log u ^ 2 := by
    unfold harmonicDerivative
    field_simp
    ring
  rw [he]
  exact (hasDerivAt_inv h₀).div (Real.hasDerivAt_log h₀) h₁

private theorem log_lower {u : ℝ} (hu : 3 ≤ u) : 1 / 2 ≤ Real.log u :=
  (show (1 : ℝ) / 2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9]).trans
    (Real.log_le_log (by norm_num) (by linarith))

private theorem harmonicKernel_bounds {u : ℝ} (hu : 3 ≤ u) :
    0 ≤ harmonicKernel u ∧ harmonicKernel u * u ≤ 2 := by
  have h₀ : 0 < u := by linarith
  have h₁ : 0 < Real.log u := by linarith [log_lower hu]
  refine ⟨div_nonneg (inv_nonneg.mpr h₀.le) h₁.le, ?_⟩
  rw [harmonicKernel, show u⁻¹ / Real.log u * u = 1 / Real.log u by field_simp]
  apply (div_le_iff₀ h₁).mpr
  linarith [log_lower hu]

private theorem harmonicDerivative_bound {u : ℝ} (hu : 3 ≤ u) :
    |harmonicDerivative u| ≤ 6 / u ^ 2 := by
  have h₀ : 0 < u := by linarith
  have h₁ : 0 < Real.log u := by linarith [log_lower hu]
  have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (log_lower hu) 2
  unfold harmonicDerivative
  rw [abs_neg, abs_of_nonneg (by positivity)]
  calc _ ≤ (u ^ 2)⁻¹ / (1 / 2) + (u ^ 2)⁻¹ / ((1 / 2) ^ 2) :=
         add_le_add (div_le_div_of_nonneg_left (by positivity) (by norm_num) (log_lower hu))
            (div_le_div_of_nonneg_left (by positivity) (by norm_num) hsq)
       _ = _ := by ring

private theorem harmonicDerivative_continuousOn {a b : ℝ} (ha : 3 ≤ a) :
    ContinuousOn harmonicDerivative (Set.Icc a b) := by
  intro u hu
  have h₀ : 0 < u := by linarith [hu.1]
  have h₁ : 0 < Real.log u := Real.log_pos (by linarith [hu.1])
  apply ContinuousAt.continuousWithinAt
  unfold harmonicDerivative
  fun_prop (disch := positivity)

/-- From the principal GRH prefix, uniformly in both real endpoints. The logarithmic
loss is harmless at the rough cutoff, and the formula keeps the half-open convention. -/
theorem reciprocal_prime_interval (H : DirichletLZerosOnLine) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, ∀ a b : ℝ, 3 ≤ a → a ≤ b → b ≤ 2 * x X →
      |(∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (p : ℝ)⁻¹) -
        (Real.log (Real.log b) - Real.log (Real.log a))| ≤ C * L X ^ 3 / Real.sqrt a := by
  obtain ⟨D, hD, hθ⟩ := theta_error H
  refine ⟨10 * D, by positivity, ?_⟩
  intro X a b ha hab hb
  let δ := D * L X ^ 2 / Real.sqrt a
  let E (u : ℝ) := chebyshevTheta u - u
  have ha₀ : 0 < a := by linarith
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have herr (u : ℝ) (hu : u ∈ Set.Icc a b) : |E u| ≤ δ * u := by
    have hu₀ := ha₀.trans_le hu.1
    have hs := Real.sqrt_le_sqrt hu.1
    have hs₀ := Real.sqrt_pos_of_pos ha₀
    have hm : Real.sqrt u * Real.sqrt a ≤ u := by
      exact (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hu₀.le)
    refine (hθ X u (ha.trans hu.1) (hu.2.trans hb)).trans ?_
    dsimp only [δ]
    rw [div_mul_eq_mul_div, le_div_iff₀ hs₀]
    calc _ = (D * L X ^ 2) * (Real.sqrt u * Real.sqrt a) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)
  have hd (u : ℝ) (hu : u ∈ Set.Icc a b) :
      HasDerivAt harmonicKernel (harmonicDerivative u) u := harmonicKernel_hasDeriv (by linarith [hu.1])
  have hdI : IntegrableOn (deriv harmonicKernel) (Set.Icc a b) :=
    (harmonicDerivative_continuousOn ha).integrableOn_Icc.congr_fun
      (fun u hu => (hd u hu).deriv.symm) measurableSet_Icc
  have hAbel := sum_mul_eq_sub_sub_integral_mul logPrime ha₀.le hab (fun u hu => (hd u hu).differentiableAt) hdI
  have heq : (∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (p : ℝ)⁻¹) =
      harmonicKernel b * chebyshevTheta b - harmonicKernel a * chebyshevTheta a -
      ∫ u in Set.Ioc a b, harmonicDerivative u * chebyshevTheta u := by
    rw [sum_filter]
    have hl (p : ℕ) : (if p.Prime then (p : ℝ)⁻¹ else 0) = harmonicKernel p * logPrime p := by
      by_cases hp : p.Prime
      · have hl := (Real.log_pos (Nat.one_lt_cast.mpr hp.one_lt)).ne'
        simp [hp, harmonicKernel, logPrime, div_mul_cancel₀ _ hl]
      · simp [hp, logPrime]
    simp_rw [hl]
    rw [hAbel]
    apply congrArg (fun z : ℝ => (harmonicKernel b * chebyshevTheta b -
      harmonicKernel a * chebyshevTheta a) - z)
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    change deriv harmonicKernel u * chebyshevTheta u = harmonicDerivative u * chebyshevTheta u
    rw [(hd u ⟨hu.1.le, hu.2⟩).deriv]
  have hI' {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioc a b)) :
      IntervalIntegrable f volume a b := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hf
  have hDθ : IntervalIntegrable (fun u => harmonicDerivative u * chebyshevTheta u) volume a b := by
    apply hI'
    exact (integrableOn_mul_sum_Icc (m := 0) logPrime ha₀.le
      (harmonicDerivative_continuousOn ha).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hDt : IntervalIntegrable (fun u => harmonicDerivative u * u) volume a b := by
    apply ((harmonicDerivative_continuousOn ha).mul continuousOn_id).intervalIntegrable_of_Icc
    exact hab
  have hK : IntervalIntegrable harmonicKernel volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    intro u hu
    exact (hd u hu).continuousAt.continuousWithinAt
  have hCont : harmonicKernel b * b - harmonicKernel a * a -
      (∫ u in a..b, harmonicDerivative u * u) = ∫ u in a..b, harmonicKernel u := by
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u => harmonicKernel u * u)
      (f' := fun u => harmonicDerivative u * u + harmonicKernel u)
      (fun u hu => by
        rw [Set.uIcc_of_le hab] at hu
        have hi : HasDerivAt (fun t : ℝ => t) 1 u := hasDerivAt_id u
        have hm := (hd u hu).mul hi
        rw [mul_one] at hm
        exact hm)
      (hDt.add hK)
    rw [intervalIntegral.integral_add hDt hK] at hFTC
    linarith only [hFTC]
  have hIntegral : |(∫ u in a..b, harmonicDerivative u * chebyshevTheta u) -
      ∫ u in a..b, harmonicDerivative u * u| ≤ 6 * δ * L X := by
    rw [← intervalIntegral.integral_sub hDθ hDt]
    apply (intervalIntegral.abs_integral_le_integral_abs hab).trans
    have hInv : IntervalIntegrable (fun u : ℝ => u⁻¹) volume a b := by
      apply ContinuousOn.intervalIntegrable_of_Icc hab
      intro u hu
      exact (continuousAt_inv₀ (ha₀.trans_le hu.1).ne').continuousWithinAt
    calc _ ≤ ∫ u in a..b, (6 * δ) * u⁻¹ := by
           apply intervalIntegral.integral_mono_on hab (hDθ.sub hDt).abs (hInv.const_mul _)
           intro u hu
           have hu₀ := ha₀.trans_le hu.1
           rw [show harmonicDerivative u * chebyshevTheta u - harmonicDerivative u * u =
             harmonicDerivative u * E u by dsimp only [E]; ring, abs_mul]
           calc _ ≤ (6 / u ^ 2) * (δ * u) :=
                  mul_le_mul (harmonicDerivative_bound (ha.trans hu.1)) (herr u hu)
                    (abs_nonneg _) (by positivity)
                _ = _ := by field_simp
         _ = (6 * δ) * Real.log (b / a) := by
           rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha₀ (ha₀.trans_le hab)]
         _ ≤ _ := by
           apply mul_le_mul_of_nonneg_left _ (by positivity)
           have hloga : 0 ≤ Real.log a := Real.log_nonneg (by linarith)
           rw [Real.log_div (ha₀.trans_le hab).ne' ha₀.ne']
           have h := Real.log_le_log (ha₀.trans_le hab) hb
           unfold L
           linarith
  have hEndpoint (u : ℝ) (hu : u ∈ Set.Icc a b) :
      |harmonicKernel u * (chebyshevTheta u - u)| ≤ 2 * δ := by
    have hu₃ := ha.trans hu.1
    obtain ⟨hK₀, hK₂⟩ := harmonicKernel_bounds hu₃
    rw [abs_mul, abs_of_nonneg hK₀]
    calc _ ≤ harmonicKernel u * (δ * u) := mul_le_mul_of_nonneg_left (herr u hu) hK₀
         _ = δ * (harmonicKernel u * u) := by ring
         _ ≤ _ := by simpa only [mul_comm δ 2] using mul_le_mul_of_nonneg_left hK₂ hδ
  have h₁ := hEndpoint b ⟨hab, le_rfl⟩
  have h₂ := hEndpoint a ⟨le_rfl, hab⟩
  rw [heq, ← integral_inv_div_log (show 1 < a by linarith) (show 1 < b by linarith),
    ← intervalIntegral.integral_of_le hab]
  change |harmonicKernel b * chebyshevTheta b - harmonicKernel a * chebyshevTheta a -
    (∫ u in a..b, harmonicDerivative u * chebyshevTheta u) - ∫ u in a..b, harmonicKernel u| ≤ _
  rw [← hCont]
  rw [show harmonicKernel b * chebyshevTheta b - harmonicKernel a * chebyshevTheta a -
    (∫ u in a..b, harmonicDerivative u * chebyshevTheta u) -
    (harmonicKernel b * b - harmonicKernel a * a - ∫ u in a..b, harmonicDerivative u * u) =
      (harmonicKernel b * (chebyshevTheta b - b) - harmonicKernel a * (chebyshevTheta a - a)) -
      ((∫ u in a..b, harmonicDerivative u * chebyshevTheta u) - ∫ u in a..b, harmonicDerivative u * u) by ring]
  calc _ ≤ (|harmonicKernel b * (chebyshevTheta b - b)| +
      |harmonicKernel a * (chebyshevTheta a - a)|) +
      |(∫ u in a..b, harmonicDerivative u * chebyshevTheta u) - ∫ u in a..b, harmonicDerivative u * u| :=
        (abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)
       _ ≤ 2 * δ + 2 * δ + 6 * δ * L X := add_le_add (add_le_add h₁ h₂) hIntegral
       _ ≤ 10 * δ * L X := by nlinarith [PowerSavingGap.one_le_L X]
       _ = _ := by dsimp only [δ]; ring

end

end Goldbach.DS5Mean
