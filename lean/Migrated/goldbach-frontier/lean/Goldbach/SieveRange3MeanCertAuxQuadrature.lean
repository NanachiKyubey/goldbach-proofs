import Goldbach.SieveRange3Defs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace Goldbach.SieveRange3MeanCert

open Set MeasureTheory
open scoped Interval

noncomputable section

lemma abs_sub_le_of_hasDerivAt {f d : ℝ → ℝ} {a b K : ℝ}
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt f (d x) x)
    (hbound : ∀ x ∈ Ioo a b, |d x| ≤ K) {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |f x - f y| ≤ K * |x - y| := by
  wlog hxy : y ≤ x generalizing x y
  · rw [abs_sub_comm (f x) (f y), abs_sub_comm x y]
    exact this hy hx (le_of_not_ge hxy)
  rcases hxy.eq_or_lt with rfl | hxy
  · simp
  obtain ⟨u, hu, hu'⟩ := exists_hasDerivAt_eq_slope f d hxy
    (hc.mono (Icc_subset_Icc hy.1 hx.2)) (fun u hu => hd u ⟨hy.1.trans_lt hu.1, hu.2.trans_le hx.2⟩)
  have h := hbound u ⟨hy.1.trans_lt hu.1, hu.2.trans_le hx.2⟩
  rwa [hu', abs_div, abs_of_pos (sub_pos.mpr hxy), div_le_iff₀ (sub_pos.mpr hxy),
    ← abs_of_pos (sub_pos.mpr hxy)] at h

lemma integral_abs_le {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (h : ∀ x ∈ Icc a b, |f x| ≤ g x) :
    |∫ x in a..b, f x| ≤ ∫ x in a..b, g x :=
  (intervalIntegral.abs_integral_le_integral_abs hab).trans
    (intervalIntegral.integral_mono_on hab (hf.abs.intervalIntegrable_of_Icc hab)
      (hg.intervalIntegrable_of_Icc hab) h)

private lemma integral_shift_pow (a b m : ℝ) (n : ℕ) :
    (∫ x in a..b, (x-m)^n) = ((b-m)^(n+1) - (a-m)^(n+1)) / (n+1) := by
  rw [intervalIntegral.integral_comp_sub_right (fun x : ℝ => x^n) m, integral_pow]

/-- Taylor's first-order error bound, also with one-sided endpoint values of the slope. -/
lemma linear_error {f d : ℝ → ℝ} {a b K : ℝ}
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt f (d x) x)
    (hK : 0 ≤ K) (hLip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |d x - d y| ≤ K * |x-y|)
    {m x : ℝ} (hm : m ∈ Icc a b) (hx : x ∈ Icc a b) :
    |f x - f m - (x-m) * d m| ≤ K / 2 * (x-m)^2 := by
  have hdc : ContinuousOn d (Icc a b) :=
    (LipschitzOnWith.of_dist_le_mul (K := ⟨K, hK⟩) (by
      intro x hx y hy
      rw [Real.dist_eq, Real.dist_eq]
      exact hLip x hx y hy)).continuousOn
  have hEq {p q : ℝ} (hp : p ∈ Icc a b) (hq : q ∈ Icc a b) (hpq : p ≤ q) :
      (∫ y in p..q, d y - d m) = f q - f p - (q-p) * d m := by
    have hsub := Icc_subset_Icc hp.1 hq.2
    have hi : IntervalIntegrable d volume p q := (hdc.mono hsub).intervalIntegrable_of_Icc hpq
    rw [intervalIntegral.integral_sub hi (intervalIntegrable_const), intervalIntegral.integral_const,
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpq (hc.mono hsub)
          (fun y hy => hd y ⟨hp.1.trans_lt hy.1, hy.2.trans_le hq.2⟩) hi, smul_eq_mul]
  rcases le_total m x with h | h
  · rw [← hEq hm hx h]
    calc
      _ ≤ ∫ y in m..x, K * (y-m) := by
        apply integral_abs_le h ((hdc.mono (Icc_subset_Icc hm.1 hx.2)).sub continuousOn_const)
          ((continuous_const.mul (continuous_id.sub continuous_const)).continuousOn)
        intro y hy
        change |d y - d m| ≤ K * (y - m)
        simpa only [abs_of_nonneg (sub_nonneg.mpr hy.1)] using
          hLip y ⟨hm.1.trans hy.1, hy.2.trans hx.2⟩ m hm
      _ = _ := by
        rw [intervalIntegral.integral_const_mul]
        have h1 : (fun y : ℝ => y - m) = fun y => (y-m)^1 := by simp
        rw [h1, integral_shift_pow]
        ring
  · have hflip : f x - f m - (x-m) * d m = -(f m - f x - (m-x) * d m) := by ring
    rw [hflip, abs_neg, ← hEq hx hm h]
    calc
      _ ≤ ∫ y in x..m, (-K) * (y-m) := by
        apply integral_abs_le h ((hdc.mono (Icc_subset_Icc hx.1 hm.2)).sub continuousOn_const)
          ((continuous_const.mul (continuous_id.sub continuous_const)).continuousOn)
        intro y hy
        change |d y - d m| ≤ (-K) * (y - m)
        simpa only [abs_of_nonpos (sub_nonpos.mpr hy.2), neg_mul, mul_neg] using
          hLip y ⟨hx.1.trans hy.1, hy.2.trans hm.2⟩ m hm
      _ = _ := by
        rw [intervalIntegral.integral_const_mul]
        have h1 : (fun y : ℝ => y - m) = fun y => (y-m)^1 := by simp
        rw [h1, integral_shift_pow]
        ring

private lemma integral_affine_center (a b c d : ℝ) :
    (∫ x in a..b, c + (x-(a+b)/2) * d) = (b-a) * c := by
  have hp : Continuous fun x : ℝ => (x-(a+b)/2) * d :=
    (continuous_id.sub continuous_const).mul continuous_const
  rw [intervalIntegral.integral_add intervalIntegrable_const (hp.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_mul_const]
  have h1 : (fun x : ℝ => x - (a+b)/2) = fun x => (x-(a+b)/2)^1 := by simp
  rw [h1, integral_shift_pow]
  ring

/-- Integrating the quadratic remainder cancels the linear term at the midpoint. -/
lemma midpoint_of_linear_error {g : ℝ → ℝ} {a b K d : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b))
    (h : ∀ x ∈ Icc a b, |g x - g ((a+b)/2) - (x-(a+b)/2) * d| ≤ K/2 * (x-(a+b)/2)^2) :
    |(∫ x in a..b, g x) - (b-a) * g ((a+b)/2)| ≤ K/24 * (b-a)^3 := by
  let m := (a+b)/2
  let line (x : ℝ) := g m + (x-m) * d
  have hl : Continuous line := continuous_const.add ((continuous_id.sub continuous_const).mul continuous_const)
  rw [← integral_affine_center a b (g m) d,
    ← intervalIntegral.integral_sub (hg.intervalIntegrable_of_Icc hab) (hl.intervalIntegrable a b)]
  calc
    _ ≤ ∫ x in a..b, K/2 * (x-m)^2 := by
      refine integral_abs_le hab (hg.sub hl.continuousOn)
        ((continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).continuousOn) ?_
      intro x hx
      simpa only [line, ← sub_sub] using h x hx
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_shift_pow]
      dsimp only [m]
      ring

/-- The one-panel trapezoid bound with Lipschitz slope. This includes intervals
with only an interior two-sided derivative. -/
lemma trapezoid_error {g d : ℝ → ℝ} {a b K : ℝ} (hab : a < b)
    (hg : ContinuousOn g (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt g (d x) x)
    (hK : 0 ≤ K) (hLip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |d x - d y| ≤ K * |x-y|) :
    |(∫ x in a..b, g x) - (b-a)/2 * (g a + g b)| ≤ K/12 * (b-a)^3 := by
  let line (x : ℝ) := (g a + g b)/2 + (x-(a+b)/2) * ((g b - g a)/(b-a))
  have hwidth : 0 < b-a := sub_pos.mpr hab
  have hl : Continuous line := continuous_const.add ((continuous_id.sub continuous_const).mul continuous_const)
  have hI : (∫ x in a..b, line x) = (b-a)/2 * (g a + g b) := by
    rw [integral_affine_center]
    ring
  rw [← hI, ← intervalIntegral.integral_sub (hg.intervalIntegrable_of_Icc hab.le) (hl.intervalIntegrable a b)]
  calc
    _ ≤ ∫ x in a..b, K/2 * ((b-a) * (x-a) - (x-a)^2) := by
      refine integral_abs_le hab.le (hg.sub hl.continuousOn) (by fun_prop) ?_
      intro x hx
      have ha := linear_error hg hd hK hLip hx (left_mem_Icc.mpr hab.le)
      have hb := linear_error hg hd hK hLip hx (right_mem_Icc.mpr hab.le)
      have hleft : 0 ≤ (b-x)/(b-a) := div_nonneg (sub_nonneg.mpr hx.2) hwidth.le
      have hright : 0 ≤ (x-a)/(b-a) := div_nonneg (sub_nonneg.mpr hx.1) hwidth.le
      rw [show g x - line x = -((b-x)/(b-a) * (g a - g x - (a-x) * d x) +
          (x-a)/(b-a) * (g b - g x - (b-x) * d x)) by
        dsimp only [line]
        field_simp [hwidth.ne']
        ring, abs_neg]
      calc
        _ ≤ (b-x)/(b-a) * (K/2 * (a-x)^2) + (x-a)/(b-a) * (K/2 * (b-x)^2) := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg hleft, abs_of_nonneg hright]
          exact add_le_add (mul_le_mul_of_nonneg_left ha hleft) (mul_le_mul_of_nonneg_left hb hright)
        _ = _ := by field_simp [hwidth.ne']; ring
    _ = _ := by
      have h1 : (fun x : ℝ => (b-a) * (x-a)) = fun x => (b-a) * (x-a)^1 := by simp
      have hlin : Continuous fun x : ℝ => (b-a) * (x-a) := by fun_prop
      have hsq : Continuous fun x : ℝ => (x-a)^2 := by fun_prop
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (hlin.intervalIntegrable a b) (hsq.intervalIntegrable a b), h1,
        intervalIntegral.integral_const_mul, integral_shift_pow, integral_shift_pow]
      ring

end

end Goldbach.SieveRange3MeanCert
