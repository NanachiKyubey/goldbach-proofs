import Goldbach.SemiprimePrimePrefix
import Mathlib.NumberTheory.AbelSummation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Partial summation of the dyadic log-weighted reciprocal prime sum. -/

namespace Goldbach.Semiprime

open Finset Filter MeasureTheory
open scoped Classical Topology Interval

noncomputable section

def shortHarmonic (Z : ℕ) : ℝ := ∑ s ∈ (Ico Z (2 * Z)).filter Nat.Prime, Real.log s / s

private def primeLog (n : ℕ) : ℝ := if n.Prime then Real.log n else 0

private lemma sum_primeLog (t : ℝ) : (∑ n ∈ Icc 0 ⌊t⌋₊, primeLog n) = Chebyshev.theta t := by
  rw [Chebyshev.theta_eq_sum_Icc, sum_filter]
  rfl

private lemma inv_sq_integrable {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.Icc a b) := by
  apply ContinuousOn.integrableOn_Icc
  intro t ht
  have h := ha.trans_le ht.1
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := positivity)

private lemma theta_integrable {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => Chebyshev.theta t / t ^ 2) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  simpa only [sum_primeLog, div_eq_mul_inv, mul_comm] using
    (integrableOn_mul_sum_Icc (m := 0) primeLog ha.le (inv_sq_integrable (b := b) ha))

private lemma abel_window {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∑ s ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, Real.log s / s) =
      Chebyshev.theta b / b - Chebyshev.theta a / a + ∫ t in a..b, Chebyshev.theta t / t ^ 2 := by
  have hd : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ (fun s : ℝ => s⁻¹) t :=
    fun t ht => differentiableAt_inv (ha.trans_le ht.1).ne'
  have hi : IntegrableOn (deriv (fun t : ℝ => t⁻¹)) (Set.Icc a b) := by
    rw [deriv_inv']
    exact (inv_sq_integrable ha).neg
  have h := sum_mul_eq_sub_sub_integral_mul primeLog ha.le hab hd hi
  simp_rw [sum_primeLog, deriv_inv, neg_mul] at h
  rw [integral_neg, sub_neg_eq_add, ← intervalIntegral.integral_of_le hab] at h
  rw [sum_filter]
  calc
    _ = ∑ s ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, (s : ℝ)⁻¹ * primeLog s := by
      refine sum_congr rfl fun s _ => ?_
      by_cases hs : s.Prime <;> simp [primeLog, hs, div_eq_mul_inv, mul_comm]
    _ = _ := by simpa only [div_eq_mul_inv, mul_comm] using h

private lemma theta_ratio_error {δ A t : ℝ} (ht : 0 < t) (hAt : A ≤ t)
    (hθ : ∀ u ≥ A, |Chebyshev.theta u - u| ≤ δ * u) : |Chebyshev.theta t / t - 1| ≤ δ := by
  calc
    _ = |Chebyshev.theta t - t| / t := by
      rw [show Chebyshev.theta t / t - 1 = (Chebyshev.theta t - t) / t by field_simp,
        abs_div, abs_of_pos ht]
    _ ≤ _ := (div_le_iff₀ ht).mpr (hθ t hAt)

private lemma integral_error {δ A z : ℝ} (hz : 0 < z) (hAz : A ≤ z)
    (hθ : ∀ u ≥ A, |Chebyshev.theta u - u| ≤ δ * u) :
    |(∫ t in z..(2 * z), Chebyshev.theta t / t ^ 2) - Real.log 2| ≤ δ * Real.log 2 := by
  have hz₂ : 0 < 2 * z := by positivity
  have hzz : z ≤ 2 * z := by linarith
  have hmain : (∫ t in z..(2 * z), t⁻¹) = Real.log 2 := by
    rw [integral_inv_of_pos hz hz₂]
    congr 1
    field_simp
  have hi := theta_integrable hz hzz
  have hk : IntervalIntegrable (fun t : ℝ => t⁻¹) volume z (2 * z) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hzz]
    intro t ht
    exact (continuousAt_inv₀ (hz.trans_le ht.1).ne').continuousWithinAt
  rw [← hmain, ← intervalIntegral.integral_sub hi hk]
  refine (intervalIntegral.abs_integral_le_integral_abs hzz).trans ?_
  calc
    _ ≤ ∫ t in z..(2 * z), δ * t⁻¹ := by
      apply intervalIntegral.integral_mono_on hzz (hi.sub hk).abs (hk.const_mul _)
      intro t ht
      have ht₀ := hz.trans_le ht.1
      rw [show Chebyshev.theta t / t ^ 2 - t⁻¹ = (Chebyshev.theta t / t - 1) * t⁻¹ by field_simp,
        abs_mul, abs_of_nonneg (inv_nonneg.mpr ht₀.le)]
      exact mul_le_mul_of_nonneg_right (theta_ratio_error ht₀ (hAz.trans ht.1) hθ) (by positivity)
    _ = _ := by rw [intervalIntegral.integral_const_mul]

private lemma endpoints {Z : ℕ} (hZ : 0 < Z) :
    shortHarmonic Z = (∑ s ∈ (Ioc Z (2 * Z)).filter Nat.Prime, Real.log s / s) +
      primeLog Z / Z - primeLog (2 * Z) / (2 * Z) := by
  have hlo : Ico Z (2 * Z) = insert Z (Ioo Z (2 * Z)) := by
    ext s; simp only [mem_Ico, mem_insert, mem_Ioo]; omega
  have hhi : Ioc Z (2 * Z) = insert (2 * Z) (Ioo Z (2 * Z)) := by
    ext s; simp only [mem_Ioc, mem_insert, mem_Ioo]; omega
  simp only [shortHarmonic, sum_filter, hlo, hhi, sum_insert (show Z ∉ Ioo Z (2 * Z) by simp),
    sum_insert (show 2 * Z ∉ Ioo Z (2 * Z) by simp)]
  simp only [primeLog, ite_div, zero_div, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem shortHarmonic_tendsto (H : DirichletLZerosOnLine) :
    Tendsto shortHarmonic atTop (𝓝 (Real.log 2)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨A, hθ⟩ := eventually_atTop.mp (eventually_theta_error H (show 0 < ε / 8 by positivity))
  have hlog : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  obtain ⟨B, hB⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hlog) (ε / 8) (by positivity))
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (max A B)] with Z hZ hlarge
  let z : ℝ := Z
  have hz : 0 < z := Nat.cast_pos.mpr hZ
  have hz₂ : z ≤ 2 * z := by linarith
  have hAz : A ≤ z := (le_max_left _ _).trans hlarge
  have hBz : B ≤ z := (le_max_right _ _).trans hlarge
  have hleft := abs_le.mp (theta_ratio_error hz hAz hθ)
  have hright := abs_le.mp (theta_ratio_error (show 0 < 2 * z by positivity) (hAz.trans hz₂) hθ)
  have hinter := abs_le.mp (integral_error hz hAz hθ)
  have hioc : (∑ s ∈ (Ioc Z (2 * Z)).filter Nat.Prime, Real.log s / s) =
      Chebyshev.theta (2 * z) / (2 * z) - Chebyshev.theta z / z +
        ∫ t in z..(2 * z), Chebyshev.theta t / t ^ 2 := by
    have hfloor : ⌊2 * z⌋₊ = 2 * Z := by
      have he : 2 * z = ((2 * Z : ℕ) : ℝ) := by simp [z]
      rw [he, Nat.floor_natCast]
    simpa only [show ⌊z⌋₊ = Z by simp [z], hfloor] using abel_window hz hz₂
  have hept (n : ℕ) (hn : B ≤ (n : ℝ)) : |primeLog n / n| ≤ ε / 8 := by
    by_cases hp : n.Prime
    · simpa only [primeLog, if_pos hp, Real.dist_eq, sub_zero] using (hB n hn).le
    · simp only [primeLog, if_neg hp, zero_div, abs_zero]
      positivity
  have heleft := abs_le.mp (hept Z hBz)
  have heright := abs_le.mp (hept (2 * Z) (by push_cast; exact hBz.trans hz₂))
  push_cast at heright
  have hδ : (ε / 8) * Real.log 2 ≤ ε / 8 :=
    mul_le_of_le_one_right (by positivity) (by linarith only [Real.log_two_lt_d9])
  rw [Real.dist_eq, endpoints hZ, hioc]
  apply abs_lt.mpr
  constructor <;> linarith only [hε, hδ, hleft.1, hleft.2, hright.1, hright.2, hinter.1, hinter.2,
    heleft.1, heleft.2, heright.1, heright.2]

lemma z_tendsto {γ : ℝ} (hγ : 0 < γ) : Tendsto (semiprimeZ γ) atTop atTop := by
  apply tendsto_atTop.mpr
  intro z
  have hpow := (tendsto_rpow_atTop hγ).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hpow.eventually_ge_atTop (z : ℝ)] with X hz
  exact Nat.cast_le.mp (hz.trans (Nat.le_ceil _))

theorem band_harmonic_tendsto (H : DirichletLZerosOnLine) {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun X : ℕ => ∑ s ∈ spShort X γ, Real.log s / s) atTop (𝓝 (Real.log 2)) :=
  (shortHarmonic_tendsto H).comp (z_tendsto hγ)

end

end Goldbach.Semiprime
