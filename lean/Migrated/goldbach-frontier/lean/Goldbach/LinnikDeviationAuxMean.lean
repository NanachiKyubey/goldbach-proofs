import Goldbach.LinnikDefs

/-!
# Module B, part 2: the mean-one identity of the doubling-map products

For a direction `w` and a parameter `t`, `fac w t v = exp(tU)/cosh(tU)` with `U = projection w v`.
Since `fac w t (-v) + fac w t v = 2`, the product `dprod w t m y = ∏_{k<m} fac w t (e(2^k y))`
has integral one over `[0,1)` for every `m`:

* `integral_doubling`: `∫₀¹ f(y) g(2y) dy = ∫₀¹ g(x) (f(x/2) + f((x+1)/2))/2 dx` for continuous
  `f`, `g` with `g` of period one;
* `dprod_succ`: `dprod (m+1) y = fac(e y) · dprod m (2y)`;
* `dprod_intervalIntegral`: induction on `m`, pairing the two preimages `x/2`, `x/2 + 1/2`,
  whose unit vectors are opposite.

Haar versions: `dprod_haar`, `dprod_haar_double` (the phase `2α`) and `dprod_haar₂` (two
independent blocks, by `integral_prod_mul`).
-/

namespace Goldbach.Linnik.Deviation

open Finset MeasureTheory

noncomputable section

/-- One factor of the mean-one product. -/
def fac (w : ℂ) (t : ℝ) (v : ℂ) : ℝ :=
  Real.exp (t * projection w v) / Real.cosh (t * projection w v)

/-- The product over one block of indices `0 ≤ k < m`, at the phases `2^k y`. -/
def dprod (w : ℂ) (t : ℝ) (m : ℕ) (y : ℝ) : ℝ :=
  ∏ k ∈ range m, fac w t (e ((2 : ℝ) ^ k * y))

lemma fac_pos (w : ℂ) (t : ℝ) (v : ℂ) : 0 < fac w t v :=
  div_pos (Real.exp_pos _) (Real.cosh_pos _)

lemma projection_neg (w v : ℂ) : projection w (-v) = -projection w v := by
  unfold projection
  simp only [Complex.neg_re, Complex.neg_im]
  ring

lemma fac_neg_add (w : ℂ) (t : ℝ) (v : ℂ) : fac w t (-v) + fac w t v = 2 := by
  unfold fac
  rw [projection_neg]
  set s := t * projection w v
  have hc := Real.cosh_pos s
  rw [show t * -projection w v = -s by ring, Real.cosh_neg, ← add_div,
    div_eq_iff hc.ne', Real.cosh_eq]
  ring

lemma continuous_projection (w : ℂ) : Continuous (projection w) := by
  unfold projection
  fun_prop

lemma continuous_e : Continuous e := by
  unfold e
  fun_prop

lemma continuous_fac (w : ℂ) (t : ℝ) : Continuous (fac w t) := by
  unfold fac
  have hp := continuous_projection w
  exact ((continuous_const.mul hp).rexp).div (Real.continuous_cosh.comp (continuous_const.mul hp))
    (fun v => (Real.cosh_pos _).ne')

lemma continuous_dprod (w : ℂ) (t : ℝ) (m : ℕ) : Continuous (dprod w t m) := by
  unfold dprod
  refine continuous_finsetProd _ (fun _ _ => ?_)
  exact (continuous_fac w t).comp (continuous_e.comp (continuous_const.mul continuous_id))

lemma dprod_pos (w : ℂ) (t : ℝ) (m : ℕ) (y : ℝ) : 0 < dprod w t m y :=
  prod_pos (fun _ _ => fac_pos _ _ _)

lemma e_add_half (x : ℝ) : e (x + 1 / 2) = -e x := by
  rw [Fourier.e_add]
  have : e (1 / 2) = -1 := by
    unfold e
    have : (2 * (Real.pi : ℂ) * ((1 / 2 : ℝ) : ℂ) * Complex.I) = Real.pi * Complex.I := by
      push_cast
      ring
    rw [this, Complex.exp_pi_mul_I]
  rw [this]
  ring

lemma e_add_natCast (x : ℝ) (n : ℕ) : e (x + n) = e x := by
  rw [Fourier.e_add]
  have : e n = 1 := (Fourier.e_eq_one_iff _).mpr ⟨n, by push_cast; rfl⟩
  rw [this, mul_one]

lemma dprod_periodic (w : ℂ) (t : ℝ) (m : ℕ) (y : ℝ) :
    dprod w t m (y + 1) = dprod w t m y := by
  unfold dprod
  refine prod_congr rfl (fun k _ => ?_)
  have : (2 : ℝ) ^ k * (y + 1) = (2 : ℝ) ^ k * y + ((2 ^ k : ℕ) : ℝ) := by
    push_cast
    ring
  rw [this, e_add_natCast]

lemma dprod_zero (w : ℂ) (t : ℝ) (y : ℝ) : dprod w t 0 y = 1 := by
  simp [dprod]

lemma dprod_succ (w : ℂ) (t : ℝ) (m : ℕ) (y : ℝ) :
    dprod w t (m + 1) y = fac w t (e y) * dprod w t m (2 * y) := by
  unfold dprod
  rw [prod_range_succ', mul_comm]
  congr 1
  · simp
  · refine prod_congr rfl (fun k _ => ?_)
    rw [pow_succ]
    ring_nf

/-- Change of variables `y ↦ 2y` on `[0,1)` against a function of period one. -/
lemma integral_doubling {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hper : ∀ x, g (x + 1) = g x) :
    ∫ x in (0 : ℝ)..1, f x * g (2 * x) =
      ∫ x in (0 : ℝ)..1, g x * ((f (x / 2) + f ((x + 1) / 2)) / 2) := by
  set h : ℝ → ℝ := fun u => f (u / 2) * g u with hh
  have hc : Continuous h := (hf.comp (continuous_id.div_const 2)).mul hg
  have step1 : (fun x => f x * g (2 * x)) = fun x => h (2 * x) := by
    funext x
    simp only [hh]
    congr 2
    ring
  rw [step1, intervalIntegral.integral_comp_mul_left h two_ne_zero]
  rw [show (2 : ℝ) * 0 = 0 by norm_num, show (2 : ℝ) * 1 = 2 by norm_num]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have h12 : ∫ x in (1 : ℝ)..2, h x = ∫ x in (0 : ℝ)..1, h (x + 1) := by
    rw [intervalIntegral.integral_comp_add_right]
    norm_num
  have hi2 : IntervalIntegrable (fun x => h (x + 1)) volume 0 1 :=
    (hc.comp (continuous_add_const 1)).intervalIntegrable _ _
  rw [h12, ← intervalIntegral.integral_add (hc.intervalIntegrable _ _) hi2]
  rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
  congr 1
  funext x
  simp only [hh, hper]
  ring

lemma dprod_intervalIntegral (w : ℂ) (t : ℝ) (m : ℕ) :
    ∫ x in (0 : ℝ)..1, dprod w t m x = 1 := by
  induction m with
  | zero => simp [dprod_zero]
  | succ m ih =>
    have hfe : Continuous fun y => fac w t (e y) := (continuous_fac w t).comp continuous_e
    have step : (fun x => dprod w t (m + 1) x) =
        fun x => fac w t (e x) * dprod w t m (2 * x) := by
      funext x
      exact dprod_succ w t m x
    rw [step, integral_doubling hfe (continuous_dprod w t m) (dprod_periodic w t m)]
    have pair : ∀ x : ℝ, fac w t (e (x / 2)) + fac w t (e ((x + 1) / 2)) = 2 := by
      intro x
      have : (x + 1) / 2 = x / 2 + 1 / 2 := by ring
      rw [this, e_add_half, add_comm]
      exact fac_neg_add w t _
    simp only [pair]
    simpa using ih

/-! ## Haar versions -/

lemma integral_haar_eq (f : ℝ → ℝ) : ∫ x, f x ∂haar = ∫ x in (0 : ℝ)..1, f x := by
  rw [intervalIntegral.integral_of_le zero_le_one, haar, circle, integral_Ico_eq_integral_Ioc]

instance haar_finite : IsFiniteMeasure haar := by
  unfold haar circle
  exact isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ico])

instance haar₂_finite : IsFiniteMeasure haar₂ := by
  unfold haar₂
  infer_instance

lemma integrable_haar {f : ℝ → ℝ} (hf : Continuous f) : Integrable f haar := by
  unfold haar circle
  exact (hf.integrableOn_Icc (a := 0) (b := 1)).mono_set Set.Ico_subset_Icc_self

lemma dprod_haar (w : ℂ) (t : ℝ) (m : ℕ) : ∫ x, dprod w t m x ∂haar = 1 := by
  rw [integral_haar_eq, dprod_intervalIntegral]

lemma dprod_haar_double (w : ℂ) (t : ℝ) (m : ℕ) :
    ∫ x, dprod w t m (2 * x) ∂haar = 1 := by
  rw [integral_haar_eq]
  have h1 : (fun x => dprod w t m (2 * x)) = fun x => (fun _ : ℝ => (1 : ℝ)) x *
      dprod w t m (2 * x) := by
    funext x
    ring
  rw [h1, integral_doubling continuous_const (continuous_dprod w t m) (dprod_periodic w t m)]
  simp only [show ((1 : ℝ) + 1) / 2 = 1 by norm_num, mul_one]
  exact dprod_intervalIntegral w t m

lemma dprod_haar₂ (w : ℂ) (t : ℝ) (i j : ℕ) :
    ∫ y, dprod w t i y.1 * dprod w t j y.2 ∂haar₂ = 1 := by
  unfold haar₂
  rw [integral_prod_mul (dprod w t i) (dprod w t j), dprod_haar, dprod_haar, mul_one]

lemma integrable_dprod₂ (w : ℂ) (t : ℝ) (i j : ℕ) :
    Integrable (fun y : ℝ × ℝ => dprod w t i y.1 * dprod w t j y.2) haar₂ := by
  unfold haar₂
  exact (integrable_haar (continuous_dprod w t i)).mul_prod
    (integrable_haar (continuous_dprod w t j))

lemma integrable_dprod_double (w : ℂ) (t : ℝ) (m : ℕ) :
    Integrable (fun x => dprod w t m (2 * x)) haar :=
  integrable_haar ((continuous_dprod w t m).comp (continuous_const.mul continuous_id))

end

end Goldbach.Linnik.Deviation
