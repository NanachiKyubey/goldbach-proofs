import Goldbach.Defs

/-! The finite Gram matrix estimate for powers with imaginary exponents. -/

namespace Goldbach.MovingWindow

open Complex Finset MeasureTheory
open scoped ComplexConjugate Interval

noncomputable section

def phase (t x : ℝ) : ℂ := (x : ℂ) ^ ((t : ℂ) * I)

theorem continuousOn_real_cpow (r : ℂ) :
    ContinuousOn (fun x : ℝ => (x : ℂ) ^ r) (Set.Ioi 0) := by
  intro x hx
  exact (continuousAt_ofReal_cpow_const x r (Or.inr hx.ne')).continuousWithinAt

private theorem phase_pair {x : ℝ} (hx : 0 < x) (t u : ℝ) :
    phase t x * conj (phase u x) = phase (t - u) x := by
  simp only [phase, cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'), ← exp_conj,
    ← exp_add, ← ofReal_log hx.le, map_mul, conj_ofReal, conj_I, ofReal_sub]
  congr 1
  ring

private theorem phase_integral_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (t : ℝ) :
    ‖∫ x in a..b, phase t x‖ ≤ 4 * b / (1 + |t|) := by
  let r : ℂ := (t : ℂ) * I
  have hre : (r + 1).re = 1 := by simp [r, Complex.mul_re]
  have him : (r + 1).im = t := by simp [r, Complex.mul_im]
  have hr : (-1 : ℝ) < r.re := by simp [r, Complex.mul_re]
  have hden : 0 < ‖r + 1‖ := by
    have h := Complex.re_le_norm (r + 1)
    rw [hre] at h
    linarith
  have hnorm : 1 + |t| ≤ 2 * ‖r + 1‖ := by
    have h₁ := Complex.re_le_norm (r + 1)
    have h₂ := Complex.abs_im_le_norm (r + 1)
    rw [hre] at h₁
    rw [him] at h₂
    linarith
  change ‖∫ x in a..b, (x : ℂ) ^ r‖ ≤ _
  rw [integral_cpow (Or.inl hr), norm_div]
  have h₁ : ‖(b : ℂ) ^ (r + 1) - (a : ℂ) ^ (r + 1)‖ ≤ 2 * b := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (ha.trans_le hab),
      Complex.norm_cpow_eq_rpow_re_of_pos ha, hre, Real.rpow_one, Real.rpow_one]
    linarith
  calc
    _ ≤ (2 * b) / ‖r + 1‖ := div_le_div_of_nonneg_right h₁ hden.le
    _ = (4 * b) / (2 * ‖r + 1‖) := by ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity [ha.trans_le hab]) (by positivity) hnorm

def phaseSum {ι : Type*} (Z : Finset ι) (w t : ι → ℝ) (c : ι → ℂ) (x : ℝ) : ℂ :=
  ∑ i ∈ Z, (w i : ℂ) * c i * phase (t i) x

theorem continuousOn_phaseSum {ι : Type*} (Z : Finset ι) (w t : ι → ℝ) (c : ι → ℂ) :
    ContinuousOn (phaseSum Z w t c) (Set.Ioi 0) :=
  continuousOn_finsetSum _ fun i _ =>
    continuousOn_const.mul (continuousOn_real_cpow ((t i : ℂ) * I))

/-- A nonnegative symmetric kernel is bounded on the weighted square sum by its row bound. -/
private theorem weighted_gram_le {ι : Type*} (Z : Finset ι) (w A : ι → ℝ) (K : ι → ι → ℝ)
    (hw : ∀ i ∈ Z, 0 ≤ w i) (hK : ∀ i j, 0 ≤ K i j) (hsymm : ∀ i j, K i j = K j i)
    {R : ℝ} (hrow : ∀ i ∈ Z, ∑ j ∈ Z, w j * K i j ≤ R) :
    (∑ i ∈ Z, ∑ j ∈ Z, w i * w j * K i j * (A i * A j)) ≤
      R * ∑ i ∈ Z, w i * A i ^ 2 := by
  let F (i j : ι) := (w i * A i ^ 2) * (w j * K i j)
  have hswap : (∑ i ∈ Z, ∑ j ∈ Z, F j i) = ∑ i ∈ Z, ∑ j ∈ Z, F i j := sum_comm
  calc
    _ ≤ ∑ i ∈ Z, ∑ j ∈ Z, (F i j / 2 + F j i / 2) := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      have hA : A i * A j ≤ (A i ^ 2 + A j ^ 2) / 2 := by nlinarith [sq_nonneg (A i - A j)]
      calc
        _ ≤ (w i * w j * K i j) * ((A i ^ 2 + A j ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left hA (by positivity [hw i hi, hw j hj, hK i j])
        _ = _ := by dsimp only [F]; rw [hsymm j i]; ring
    _ = ∑ i ∈ Z, ∑ j ∈ Z, F i j := by
      simp only [sum_add_distrib, ← sum_div, hswap]
      ring
    _ = ∑ i ∈ Z, (w i * A i ^ 2) * ∑ j ∈ Z, w j * K i j := by
      simp only [F, mul_sum]
    _ ≤ ∑ i ∈ Z, (w i * A i ^ 2) * R :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hrow i hi) (by positivity [hw i hi])
    _ = _ := by rw [← sum_mul, mul_comm]

/-- Mean square of logarithmic phases on a positive real interval, in terms of the
weighted row sums of the reciprocal-distance kernel. -/
theorem phaseSum_sq_integral {ι : Type*} (Z : Finset ι) (w t : ι → ℝ) (c : ι → ℂ)
    (hw : ∀ i ∈ Z, 0 ≤ w i) {R a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hrow : ∀ i ∈ Z, ∑ j ∈ Z, w j / (1 + |t i - t j|) ≤ R) :
    (∫ x in a..b, ‖phaseSum Z w t c x‖ ^ 2) ≤
      (4 * b) * R * ∑ i ∈ Z, w i * ‖c i‖ ^ 2 := by
  let C (i : ι) : ℂ := (w i : ℂ) * c i
  let F (i j : ι) (x : ℝ) : ℂ := (C i * conj (C j)) * phase (t i - t j) x
  let K (i j : ι) : ℝ := (1 + |t i - t j|)⁻¹
  have hb : 0 < b := ha.trans_le hab
  have hcont (i j : ι) : ContinuousOn (F i j) (Set.Icc a b) :=
    (continuousOn_const.mul (continuousOn_real_cpow _)).mono fun _ hx => ha.trans_le hx.1
  have hprod (x : ℝ) (hx : 0 < x) :
      ((‖phaseSum Z w t c x‖ ^ 2 : ℝ) : ℂ) = ∑ i ∈ Z, ∑ j ∈ Z, F i j x := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    change (∑ i ∈ Z, C i * phase (t i) x) * conj (∑ j ∈ Z, C j * phase (t j) x) = _
    rw [map_sum, sum_mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [map_mul, mul_mul_mul_comm, phase_pair hx]
  have heq : (∫ x in a..b, ‖phaseSum Z w t c x‖ ^ 2) =
      ‖∑ i ∈ Z, ∑ j ∈ Z, ∫ x in a..b, F i j x‖ := by
    have he : (∫ x in a..b, ((‖phaseSum Z w t c x‖ ^ 2 : ℝ) : ℂ)) =
        ∑ i ∈ Z, ∑ j ∈ Z, ∫ x in a..b, F i j x := by
      calc
        _ = ∫ x in a..b, ∑ i ∈ Z, ∑ j ∈ Z, F i j x := by
          apply intervalIntegral.integral_congr
          rw [Set.uIcc_of_le hab]
          exact fun x hx => hprod x (ha.trans_le hx.1)
        _ = _ := by
          rw [intervalIntegral.integral_finsetSum (fun i _ =>
            (continuousOn_finsetSum _ fun j _ => hcont i j).intervalIntegrable_of_Icc hab)]
          exact sum_congr rfl (fun i _ => intervalIntegral.integral_finsetSum fun j _ =>
            (hcont i j).intervalIntegrable_of_Icc hab)
    rw [intervalIntegral.integral_ofReal] at he
    rw [← he, Complex.norm_real, Real.norm_of_nonneg]
    exact intervalIntegral.integral_nonneg hab fun x _ => sq_nonneg _
  have hentry (i j : ι) (hi : i ∈ Z) (hj : j ∈ Z) :
      ‖∫ x in a..b, F i j x‖ ≤ (4 * b) * (w i * w j * K i j * (‖c i‖ * ‖c j‖)) := by
    show ‖∫ x in a..b, (C i * conj (C j)) * phase (t i - t j) x‖ ≤ _
    rw [intervalIntegral.integral_const_mul, norm_mul, norm_mul, Complex.norm_conj]
    have hC (k : ι) (hk : k ∈ Z) : ‖C k‖ = w k * ‖c k‖ := by
      simp only [C, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw k hk)]
    rw [hC i hi, hC j hj]
    calc
      _ ≤ (w i * ‖c i‖ * (w j * ‖c j‖)) * (4 * b / (1 + |t i - t j|)) :=
        mul_le_mul_of_nonneg_left (phase_integral_le ha hab _) (by positivity [hw i hi, hw j hj])
      _ = _ := by dsimp only [K]; rw [div_eq_mul_inv]; ring
  have hsymm (i j : ι) : K i j = K j i := by simp only [K, abs_sub_comm (t i) (t j)]
  have hg := weighted_gram_le Z w (fun i => ‖c i‖) K hw (by intro i j; dsimp [K]; positivity)
    hsymm (R := R) (by simpa only [K, div_eq_mul_inv] using hrow)
  rw [heq]
  calc
    _ ≤ ∑ i ∈ Z, ∑ j ∈ Z, ‖∫ x in a..b, F i j x‖ :=
      (norm_sum_le _ _).trans (sum_le_sum fun i _ => norm_sum_le _ _)
    _ ≤ (4 * b) * ∑ i ∈ Z, ∑ j ∈ Z, w i * w j * K i j * (‖c i‖ * ‖c j‖) := by
      simp only [mul_sum]
      exact sum_le_sum fun i hi => sum_le_sum fun j hj => hentry i j hi hj
    _ ≤ (4 * b) * (R * ∑ i ∈ Z, w i * ‖c i‖ ^ 2) := mul_le_mul_of_nonneg_left hg (by positivity)
    _ = _ := by ring

end

end Goldbach.MovingWindow
