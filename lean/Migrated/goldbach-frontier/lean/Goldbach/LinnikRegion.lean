import Goldbach.LinnikRegionAux

/-!
# Linnik module A: region geometry and the exact maximum of `|Q|` on `D_λ`

Deliverables (namespace `Goldbach`, no hypotheses):

* `lk_region_of : lk_region`: compactness, convexity, the radial bound `‖z‖ ≤ γ` and the
  strict nesting `region γ ⊆ interior (region γ')` (geometry in `LinnikRegionAux`).
* `lk_quadratic_max_of : lk_quadratic_max`: `‖Q z‖ ≤ r - b = height` on `region lam`, with
  equality at the positive real root `x₊` of `x^2 - r x - r`.

Proof of the upper bound, with `r = linear = lam^2/2`, `b = bias`, `x = z.re`, `y = z.im`,
`v = x^2 + y^2`. The direction `(x - v, y)` in the definition of the region gives
`g := v (1 + r - x) - r ≤ 0`. The exact identity `key_identity`
`(1 - v) ((r-b)^2 - ‖Q z‖^2) = y^2 (v^2 + 2 b v - 4 b) + K g`, with
`K = (2b - v) x + (r - 1) v + 2b - r`, has `K ≤ 0` on `‖z‖ ≤ lam`. For `v ≥ (9/25)^2` the
middle factor is nonnegative, so the right side is nonnegative. For `v < (9/25)^2` the
triangle inequality gives `‖Q z‖ ≤ (9/25)^2 + (9/25) r + b ≤ r - b`.
No maximum modulus principle is needed.
-/

namespace Goldbach

open Set Metric Filter
open scoped Topology

noncomputable section

namespace Linnik.RegionA

lemma lam_pos : 0 < lam := by norm_num [lam]

lemma lam_lt_one : lam < 1 := by norm_num [lam]

lemma lam_sq : lam ^ 2 = 2 * linear := by norm_num [lam, linear]

lemma linear_pos : 0 < linear := by norm_num [linear]

lemma bias_pos : 0 < bias := by norm_num [bias]

lemma height_pos : 0 < height := by norm_num [height, linear, bias]

/-- Forward characterization of `D_λ`: the direction `(x - v, y)`, proportional to
`M(z)⁻¹ z`, gives `v (1 + r - x) ≤ r`. -/
lemma region_lam_curve {z : ℂ} (hz : z ∈ region lam) :
    (z.re ^ 2 + z.im ^ 2) * (1 + linear - z.re) ≤ linear := by
  have hnorm : ‖z‖ ≤ lam := region_norm_le lam_pos.le hz
  have hx1 : z.re < 1 := lt_of_le_of_lt ((Complex.re_le_norm z).trans hnorm) lam_lt_one
  have h := region_forall hz ⟨z.re - (z.re ^ 2 + z.im ^ 2), z.im⟩
  have hp : projection ⟨z.re - (z.re ^ 2 + z.im ^ 2), z.im⟩ z =
      (z.re ^ 2 + z.im ^ 2) * (1 - z.re) := by
    simp only [projection]; ring
  have hm : moment ⟨z.re - (z.re ^ 2 + z.im ^ 2), z.im⟩ z =
      (z.re ^ 2 + z.im ^ 2) * (1 - z.re) * (1 - (z.re ^ 2 + z.im ^ 2)) / 2 := by
    simp only [moment]; ring
  rw [hp, hm, lam_sq] at h
  have hv0 : 0 ≤ z.re ^ 2 + z.im ^ 2 := by positivity
  rcases eq_or_lt_of_le hv0 with h0 | hpos
  · rw [← h0]; linarith [linear_pos]
  · have hq : 0 < (z.re ^ 2 + z.im ^ 2) * (1 - z.re) := mul_pos hpos (by linarith)
    have h' : ((z.re ^ 2 + z.im ^ 2) * (1 - z.re)) * ((z.re ^ 2 + z.im ^ 2) * (1 - z.re)) ≤
        ((z.re ^ 2 + z.im ^ 2) * (1 - z.re)) * (linear * (1 - (z.re ^ 2 + z.im ^ 2))) := by
      nlinarith
    have := le_of_mul_le_mul_left h' hq
    nlinarith

/-- The exact polynomial identity behind the maximum. -/
lemma key_identity (x y r b : ℝ) :
    (1 - (x ^ 2 + y ^ 2)) * ((r - b) ^ 2 -
      ((x ^ 2 - y ^ 2 - r * x - b) ^ 2 + (2 * x * y - r * y) ^ 2)) =
    y ^ 2 * ((x ^ 2 + y ^ 2) ^ 2 + 2 * b * (x ^ 2 + y ^ 2) - 4 * b) +
      ((2 * b - (x ^ 2 + y ^ 2)) * x + (r - 1) * (x ^ 2 + y ^ 2) + 2 * b - r) *
        ((x ^ 2 + y ^ 2) * (1 + r - x) - r) := by
  ring

lemma quad_re (z : ℂ) : (quad z).re = z.re ^ 2 - z.im ^ 2 - linear * z.re - bias := by
  unfold quad
  rw [Complex.sub_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re, pow_two z,
    Complex.mul_re]
  ring

lemma quad_im (z : ℂ) : (quad z).im = 2 * z.re * z.im - linear * z.im := by
  unfold quad
  rw [Complex.sub_im, Complex.sub_im, Complex.im_ofReal_mul, Complex.ofReal_im, pow_two z,
    Complex.mul_im]
  ring

lemma quad_norm_sq (z : ℂ) : ‖quad z‖ ^ 2 =
    (z.re ^ 2 - z.im ^ 2 - linear * z.re - bias) ^ 2 + (2 * z.re * z.im - linear * z.im) ^ 2 := by
  rw [norm_sq_eq, quad_re, quad_im]

/-- The multiplier `K` of the curve equation is nonpositive on `|x| ≤ 1`, `0 ≤ v ≤ lam^2`. -/
lemma K_nonpos {x v : ℝ} (hx1 : x ≤ 1) (hx2 : -1 ≤ x) (hv0 : 0 ≤ v) (hv : v ≤ 2 * linear) :
    (2 * bias - v) * x + (linear - 1) * v + 2 * bias - linear ≤ 0 := by
  have h1 : 2 * bias * x ≤ 2 * bias * 1 :=
    mul_le_mul_of_nonneg_left hx1 (by linarith [bias_pos])
  have h2 : 0 ≤ v * (1 + x) := mul_nonneg hv0 (by linarith)
  have hr : linear * v ≤ linear * (2 * linear) := mul_le_mul_of_nonneg_left hv linear_pos.le
  have hnum : 4 * bias + linear * (2 * linear) - linear ≤ 0 := by norm_num [linear, bias]
  nlinarith

lemma E_nonneg {v : ℝ} (hv : 81 / 625 ≤ v) : 0 ≤ v ^ 2 + 2 * bias * v - 4 * bias := by
  have h2 : (81 / 625 : ℝ) * (81 / 625) ≤ v * v := mul_le_mul hv hv (by norm_num) (by linarith)
  unfold bias
  nlinarith

/-- The upper bound `‖Q z‖ ≤ r - b` on `D_λ`. -/
lemma quad_norm_le {z : ℂ} (hz : z ∈ region lam) : ‖quad z‖ ≤ height := by
  have hnorm : ‖z‖ ≤ lam := region_norm_le lam_pos.le hz
  have hcurve := region_lam_curve hz
  have hn2 : z.re ^ 2 + z.im ^ 2 ≤ 2 * linear := by
    rw [← norm_sq_eq, ← lam_sq]
    exact pow_le_pow_left₀ (norm_nonneg z) hnorm 2
  have hxabs : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans (hnorm.trans lam_lt_one.le)
  by_cases hv : (81 / 625 : ℝ) ≤ z.re ^ 2 + z.im ^ 2
  · have hid := key_identity z.re z.im linear bias
    have hK := K_nonpos (abs_le.1 hxabs).2 (abs_le.1 hxabs).1 (by positivity) hn2
    have hg : (z.re ^ 2 + z.im ^ 2) * (1 + linear - z.re) - linear ≤ 0 := by linarith
    have hKg := mul_nonneg_of_nonpos_of_nonpos hK hg
    have hE := mul_nonneg (sq_nonneg z.im) (E_nonneg hv)
    have h1v : 0 < 1 - (z.re ^ 2 + z.im ^ 2) := by
      have : 2 * linear < 1 := by norm_num [linear]
      linarith
    have hD : 0 ≤ (linear - bias) ^ 2 - ‖quad z‖ ^ 2 := by
      rw [quad_norm_sq]
      have h' : (1 - (z.re ^ 2 + z.im ^ 2)) * 0 ≤ (1 - (z.re ^ 2 + z.im ^ 2)) *
          ((linear - bias) ^ 2 - ((z.re ^ 2 - z.im ^ 2 - linear * z.re - bias) ^ 2 +
            (2 * z.re * z.im - linear * z.im) ^ 2)) := by
        rw [mul_zero, hid]; linarith
      exact le_of_mul_le_mul_left h' h1v
    have : ‖quad z‖ ^ 2 ≤ height ^ 2 := by unfold height; linarith
    exact (sq_le_sq₀ (norm_nonneg _) height_pos.le).1 this
  · replace hv := not_le.1 hv
    have hzn : ‖z‖ < 9 / 25 := by
      have : ‖z‖ ^ 2 < (9 / 25) ^ 2 := by
        rw [norm_sq_eq]; linarith [show ((9 : ℝ) / 25) ^ 2 = 81 / 625 by norm_num]
      exact (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).1 this
    have htri : ‖quad z‖ ≤ ‖z‖ ^ 2 + linear * ‖z‖ + bias := by
      unfold quad
      calc ‖z ^ 2 - (linear : ℂ) * z - (bias : ℂ)‖
          ≤ ‖z ^ 2 - (linear : ℂ) * z‖ + ‖(bias : ℂ)‖ := norm_sub_le _ _
        _ ≤ ‖z ^ 2‖ + ‖(linear : ℂ) * z‖ + ‖(bias : ℂ)‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
        _ = ‖z‖ ^ 2 + linear * ‖z‖ + bias := by
          rw [norm_pow, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg linear_pos.le, Real.norm_of_nonneg bias_pos.le]
    have hsq : ‖z‖ ^ 2 ≤ (9 / 25) ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hzn.le 2
    have hlin : linear * ‖z‖ ≤ linear * (9 / 25) :=
      mul_le_mul_of_nonneg_left hzn.le linear_pos.le
    have hnum : (9 / 25 : ℝ) ^ 2 + linear * (9 / 25) + bias ≤ height := by
      norm_num [height, linear, bias]
    linarith

/-- The positive root `x₊ = (r + √(r^2 + 4r))/2` of `x^2 - r x - r`. -/
def xPlus : ℝ := (linear + Real.sqrt (linear ^ 2 + 4 * linear)) / 2

lemma sqrt_disc_sq : Real.sqrt (linear ^ 2 + 4 * linear) ^ 2 = linear ^ 2 + 4 * linear :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (by linarith [linear_pos]))

lemma xPlus_root : xPlus ^ 2 - linear * xPlus - linear = 0 := by
  unfold xPlus
  linear_combination sqrt_disc_sq / 4

lemma xPlus_pos : 0 < xPlus := by
  unfold xPlus
  have := Real.sqrt_nonneg (linear ^ 2 + 4 * linear)
  linarith [linear_pos]

lemma xPlus_lt_one : xPlus < 1 := by
  have hs0 := Real.sqrt_nonneg (linear ^ 2 + 4 * linear)
  have hlt : Real.sqrt (linear ^ 2 + 4 * linear) < 2 - linear := by
    rw [← sq_lt_sq₀ hs0 (by norm_num [linear]), sqrt_disc_sq]
    norm_num [linear]
  unfold xPlus
  linarith

/-- The real endpoint `x₊` lies in `D_λ`. -/
lemma xPlus_mem : (xPlus : ℂ) ∈ region lam := by
  refine ⟨?_, fun w _ => ?_⟩
  · rw [Complex.norm_real, Real.norm_of_nonneg xPlus_pos.le]; exact xPlus_lt_one.le
  · simp only [projection, moment, Complex.ofReal_re, Complex.ofReal_im]
    rw [lam_sq]
    have hr : xPlus ^ 2 = linear * (1 + xPlus) := by linear_combination xPlus_root
    have h1 : 0 ≤ linear * (1 - xPlus) * w.im ^ 2 :=
      mul_nonneg (mul_nonneg linear_pos.le (by linarith [xPlus_lt_one])) (sq_nonneg _)
    have h3 : w.re ^ 2 * xPlus ^ 2 = w.re ^ 2 * (linear * (1 + xPlus)) := by rw [hr]
    nlinarith [h1, h3]

lemma quad_xPlus : quad (xPlus : ℂ) = ((height : ℝ) : ℂ) := by
  have h : xPlus ^ 2 - linear * xPlus - bias = height := by
    unfold height; linarith [xPlus_root]
  unfold quad
  rw [← h]
  push_cast
  ring

end Linnik.RegionA

open Linnik Linnik.RegionA

/-- Module A, region geometry: compactness, convexity, radial bound and strict nesting. -/
theorem lk_region_of : lk_region := by
  unfold lk_region
  exact ⟨fun γ hγ _ => ⟨isCompact_region γ, convex_region γ, fun _ hz => region_norm_le hγ.le hz⟩,
    fun _ _ hγ hγγ' hγ' => region_subset_interior hγ hγγ' hγ'⟩

/-- Module A, exact maximum: `max_{D_λ} |z^2 - r z - b| = r - b = 6599/31250`. -/
theorem lk_quadratic_max_of : lk_quadratic_max := by
  unfold lk_quadratic_max
  refine ⟨⟨(xPlus : ℂ), xPlus_mem, ?_⟩, ?_⟩
  · show ‖quad (xPlus : ℂ)‖ = height
    rw [quad_xPlus, Complex.norm_real, Real.norm_of_nonneg height_pos.le]
  · rintro _ ⟨z, hz, rfl⟩
    exact quad_norm_le hz

end

end Goldbach
