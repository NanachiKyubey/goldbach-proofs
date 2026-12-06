import Goldbach.LinnikDefs

/-!
# Module B, part 1: the entropy certificate and the log-cosh tangent inequality

* `entropy_hasSum`: `2 I(g) = ∑_{k ≥ 0} g^{2k+2} / ((2k+1)(k+1))` for `0 ≤ g < 1`.
* `entropy_certificate : lk_entropy`: four positive terms at `g = 131/200` beat `(67/200) log 2`.
* `logcosh_tangent`: for `x₀ > 0`, `log cosh x ≤ log cosh x₀ + tanh x₀/(2x₀) · (x² - x₀²)`,
  i.e. the tangent line of the concave function `s ↦ log cosh √s` at `s = x₀²`.
* `entropy_eq_value`: at `x₀ = (log(1+γ) - log(1-γ))/2` one has `γ x₀ - log cosh x₀ = I(γ)`.
-/

namespace Goldbach.Linnik.Deviation

open Finset Real

/-- The entropy as a series of positive terms. -/
lemma entropy_hasSum {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1) :
    HasSum (fun k : ℕ => g ^ (2 * k + 2) / ((2 * (k : ℝ) + 1) * ((k : ℝ) + 1)))
      (2 * entropy g) := by
  have hsq : |g ^ 2| < 1 := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  have habs : |g| < 1 := by rw [abs_of_nonneg hg0]; exact hg1
  have h1 := hasSum_pow_div_log_of_abs_lt_one hsq
  have h2 := (hasSum_log_sub_log_of_abs_lt_one habs).mul_left g
  have h3 := h2.sub h1
  have hlog : Real.log (1 - g ^ 2) = Real.log (1 + g) + Real.log (1 - g) := by
    rw [← Real.log_mul (by linarith) (by linarith)]
    congr 1
    ring
  have heq : (fun k : ℕ => g ^ (2 * k + 2) / ((2 * (k : ℝ) + 1) * ((k : ℝ) + 1))) =
      (fun b : ℕ => g * (2 * (1 / (2 * (b : ℝ) + 1)) * g ^ (2 * b + 1)) -
        (g ^ 2) ^ (b + 1) / ((b : ℝ) + 1)) := by
    funext k
    have hk1 : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    field_simp
    ring
  have hval : 2 * entropy g =
      g * (Real.log (1 + g) - Real.log (1 - g)) - -Real.log (1 - g ^ 2) := by
    unfold entropy
    rw [hlog]
    ring
  rw [heq, hval]
  exact h3

theorem entropy_certificate : lk_entropy := by
  unfold lk_entropy
  have hg0 : (0 : ℝ) ≤ γ₀ := by norm_num [γ₀]
  have hg1 : γ₀ < 1 := by norm_num [γ₀]
  have hS := sum_le_hasSum (range 4)
    (fun k _ => div_nonneg (pow_nonneg hg0 _) (by positivity)) (entropy_hasSum hg0 hg1)
  have hl := Real.log_two_lt_d9
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hS
  norm_num [γ₀] at hS
  norm_num [rate, γ₀]
  linarith

/-- `v sinh u ≤ u sinh v` for `0 ≤ u ≤ v`, by comparing the power series termwise. -/
lemma sinh_ratio {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) : v * Real.sinh u ≤ u * Real.sinh v := by
  have hv : 0 ≤ v := hu.trans huv
  have h1 := (Real.hasSum_sinh u).mul_left v
  have h2 := (Real.hasSum_sinh v).mul_left u
  refine hasSum_le (fun n => ?_) h1 h2
  have hp : u ^ (2 * n) ≤ v ^ (2 * n) := pow_le_pow_left₀ hu huv _
  have key : v * u ^ (2 * n + 1) ≤ u * v ^ (2 * n + 1) := by
    rw [pow_succ, pow_succ]
    have := mul_le_mul_of_nonneg_left hp (mul_nonneg hu hv)
    nlinarith
  have hf : (0 : ℝ) < ((2 * n + 1).factorial : ℝ) := by positivity
  rw [mul_div_assoc', mul_div_assoc']
  exact div_le_div_of_nonneg_right key hf.le

/-- `tanh` is star-shaped on `[0, ∞)`: `a tanh b ≤ b tanh a` for `0 ≤ a ≤ b`. -/
lemma tanh_star {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : a * Real.tanh b ≤ b * Real.tanh a := by
  have hca := Real.cosh_pos a
  have hcb := Real.cosh_pos b
  have key := sinh_ratio (u := b - a) (v := a + b) (by linarith) (by linarith)
  have e1 : Real.sinh (a + b) = Real.sinh b * Real.cosh a + Real.cosh b * Real.sinh a := by
    rw [add_comm, Real.sinh_add]
  have e2 : Real.sinh (b - a) = Real.sinh b * Real.cosh a - Real.cosh b * Real.sinh a :=
    Real.sinh_sub b a
  rw [e1, e2] at key
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, mul_div_assoc', mul_div_assoc',
    div_le_div_iff₀ hcb hca]
  nlinarith

lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos x)

/-- The tangent line of `s ↦ log cosh √s` at `s = x₀²`, written in the variable `x = √s`. -/
lemma logcosh_tangent {x₀ : ℝ} (hx₀ : 0 < x₀) (x : ℝ) :
    Real.log (Real.cosh x) ≤
      Real.log (Real.cosh x₀) + Real.tanh x₀ / (2 * x₀) * (x ^ 2 - x₀ ^ 2) := by
  wlog hx : 0 ≤ x generalizing x
  · have := this (-x) (by linarith)
    simpa [Real.cosh_neg, neg_sq] using this
  set κ := Real.tanh x₀ / (2 * x₀) with hκ
  let D : ℝ → ℝ := fun x =>
    Real.log (Real.cosh x₀) + κ * (x ^ 2 - x₀ ^ 2) - Real.log (Real.cosh x)
  have hD : ∀ y, HasDerivAt D (κ * (2 * y) - Real.tanh y) y := by
    intro y
    have h1 : HasDerivAt (fun x => Real.log (Real.cosh x)) (Real.sinh y / Real.cosh y) y :=
      (Real.hasDerivAt_cosh y).log (Real.cosh_pos y).ne'
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2 - x₀ ^ 2) (2 * y) y := by
      simpa using (hasDerivAt_pow 2 y).sub_const (x₀ ^ 2)
    have := ((h2.const_mul κ).const_add (Real.log (Real.cosh x₀))).sub h1
    rw [Real.tanh_eq_sinh_div_cosh]
    exact this
  have hDc : Continuous D := by
    have : Continuous fun x => Real.log (Real.cosh x) :=
      Real.continuous_cosh.log (fun y => (Real.cosh_pos y).ne')
    exact (continuous_const.add (continuous_const.mul
      ((continuous_pow 2).sub continuous_const))).sub this
  have hD0 : D x₀ = 0 := by simp [D]
  have hκ2 : ∀ y, κ * (2 * y) = y * Real.tanh x₀ / x₀ := by
    intro y
    rw [hκ]
    field_simp
  suffices h : 0 ≤ D x by
    simp only [D] at h
    linarith
  rcases le_total x x₀ with h | h
  · have hanti : AntitoneOn D (Set.Icc 0 x₀) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 x₀) hDc.continuousOn
      · intro y _
        exact (hD y).differentiableAt.differentiableWithinAt
      · intro y hy
        rw [interior_Icc] at hy
        rw [(hD y).deriv, hκ2, sub_nonpos, div_le_iff₀ hx₀]
        have := tanh_star hy.1.le hy.2.le
        linarith
    have := hanti ⟨hx, h⟩ ⟨hx₀.le, le_refl _⟩ h
    linarith
  · have hmono : MonotoneOn D (Set.Ici x₀) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici x₀) hDc.continuousOn
      · intro y _
        exact (hD y).differentiableAt.differentiableWithinAt
      · intro y hy
        rw [interior_Ici] at hy
        rw [(hD y).deriv, hκ2, sub_nonneg, le_div_iff₀ hx₀]
        have := tanh_star hx₀.le (le_of_lt hy)
        linarith
    have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h) h
    linarith

/-- The optimal Chernoff parameter: `x₀ = artanh γ` gives the exponent `I(γ)`. -/
lemma entropy_eq_value {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) :
    0 < (Real.log (1 + γ) - Real.log (1 - γ)) / 2 ∧
      γ * ((Real.log (1 + γ) - Real.log (1 - γ)) / 2) -
        Real.log (Real.cosh ((Real.log (1 + γ) - Real.log (1 - γ)) / 2)) = entropy γ := by
  set x₀ := (Real.log (1 + γ) - Real.log (1 - γ)) / 2 with hx₀
  have hp : 0 < 1 + γ := by linarith
  have hm : 0 < 1 - γ := by linarith
  constructor
  · have : Real.log (1 - γ) < Real.log (1 + γ) := Real.log_lt_log hm (by linarith)
    rw [hx₀]
    linarith
  · set a := Real.exp x₀ with ha
    have ha0 : 0 < a := Real.exp_pos _
    have ha2 : a * a = (1 + γ) / (1 - γ) := by
      rw [ha, ← Real.exp_add]
      have : x₀ + x₀ = Real.log (1 + γ) - Real.log (1 - γ) := by rw [hx₀]; ring
      rw [this, Real.exp_sub, Real.exp_log hp, Real.exp_log hm]
    have hcosh : Real.cosh x₀ = 1 / ((1 - γ) * a) := by
      rw [Real.cosh_eq, Real.exp_neg, ← ha]
      field_simp
      field_simp at ha2
      nlinarith
    have hlog : Real.log (Real.cosh x₀) = -(Real.log (1 - γ) + x₀) := by
      rw [hcosh, one_div, Real.log_inv, Real.log_mul hm.ne' ha0.ne', ha, Real.log_exp]
    rw [hlog]
    unfold entropy
    rw [hx₀]
    ring

end Goldbach.Linnik.Deviation
