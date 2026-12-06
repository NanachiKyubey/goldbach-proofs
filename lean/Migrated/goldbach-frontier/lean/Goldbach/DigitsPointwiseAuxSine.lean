import Goldbach.DigitsPointwiseAuxFar
import Goldbach.ModelMajorAux2

/-!
# Goldbach.DigitsPointwiseAuxSine: the digit polynomial away from the integers (module M5)

For `g ≥ 43`, `b < g` and `x` at distance `≥ 1/(2g)` from every integer,
`‖digitPoly g b x‖ ≤ (7/10)(g - 1)`.

Route: `f(x) = F(x) - e(b x)` with `F(x) = ∑_{d<g} e(d x)`; `‖F(x)‖ ‖e(x) - 1‖ ≤ 2` (geometric sum);
`‖e(x) - 1‖ = 2 |sin(π y)|`, `y = x - round x`; monotonicity of `sin` on `[0, π/2]` gives
`‖e(x) - 1‖ ≥ 2 sin(π/(2g))`; finally `sin t ≥ t - t³/6` at `t = π/(2g)` (`sin_bound`):
Jordan's inequality alone is not enough at this point.
-/

namespace Goldbach

namespace DigitsPointwise

open Finset
open Goldbach.Digits

/-- The sharp lower bound for `sin(π/(2t))`: `1 ≤ sin(π/(2t)) · (0.7 (t - 1) - 1)` for `t ≥ 43`.
(`Real.sin_gt_sub_cube` at `π/(2t)`, `3.14 < π < 3.15`.) -/
theorem sin_bound (t : ℝ) (ht : 43 ≤ t) :
    1 ≤ Real.sin (Real.pi * (1 / (2 * t))) * (7 / 10 * (t - 1) - 1) := by
  have ht0 : 0 < t := by linarith
  have htne : t ≠ 0 := ht0.ne'
  have hπ1 : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hπ2 : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hx0 : 0 < Real.pi * (1 / (2 * t)) := by positivity
  have hxt : Real.pi * (1 / (2 * t)) * t = Real.pi / 2 := by field_simp
  generalize Real.pi * (1 / (2 * t)) = x at hx0 hxt ⊢
  have hxt1 : (1.57 : ℝ) < x * t := by rw [hxt]; linarith
  have hxt2 : x * t < (1.575 : ℝ) := by rw [hxt]; linarith
  have hx43 : x * 43 ≤ x * t := mul_le_mul_of_nonneg_left ht hx0.le
  have hx1 : x < (0.0367 : ℝ) := by linarith
  have hx2 : x ^ 2 < (0.00135 : ℝ) := by nlinarith
  have hsin := Real.sin_gt_sub_cube hx0
  have hsle := Real.sin_le hx0.le
  have hB : (0.9997 : ℝ) < 1 - x ^ 2 / 6 := by linarith
  have h5 : (1.57 : ℝ) * 0.9997 < (x * t) * (1 - x ^ 2 / 6) :=
    mul_lt_mul'' hxt1 hB (by norm_num) (by norm_num)
  have h3 : (x - x ^ 3 / 6) * t < Real.sin x * t := mul_lt_mul_of_pos_right hsin ht0
  have h4 : (x - x ^ 3 / 6) * t = (x * t) * (1 - x ^ 2 / 6) := by ring
  have h1 : (1.5695 : ℝ) < Real.sin x * t := by linarith
  nlinarith [h1, hsle, hx1]

/-- `|sin(π y)| = sin(π |y|)` for `|y| ≤ 1/2`. -/
theorem abs_sin_pi_eq (y : ℝ) (hy : |y| ≤ 1 / 2) :
    |Real.sin (Real.pi * y)| = Real.sin (Real.pi * |y|) := by
  have hπ := Real.pi_pos
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h] at hy ⊢
    refine abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hπ.le h) ?_)
    nlinarith
  · rw [abs_of_nonpos h] at hy ⊢
    have h1 : Real.sin (Real.pi * y) = -Real.sin (Real.pi * -y) := by
      rw [mul_neg, Real.sin_neg, neg_neg]
    rw [h1, abs_neg]
    refine abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hπ.le (by linarith)) ?_)
    nlinarith

/-- Monotonicity of `sin` on `[0, π/2]` in the form needed: `δ ≤ |y| ≤ 1/2` gives
`sin(π δ) ≤ |sin(π y)|`. -/
theorem sin_le_abs_sin (δ y : ℝ) (hδ : 0 ≤ δ) (hy1 : |y| ≤ 1 / 2) (hy2 : δ ≤ |y|) :
    Real.sin (Real.pi * δ) ≤ |Real.sin (Real.pi * y)| := by
  have hπ := Real.pi_pos
  rw [abs_sin_pi_eq y hy1]
  apply Real.sin_le_sin_of_le_of_le_pi_div_two
  · have := mul_nonneg hπ.le hδ
    linarith
  · have := mul_le_mul_of_nonneg_left hy1 hπ.le
    linarith
  · exact mul_le_mul_of_nonneg_left hy2 hπ.le

/-- At distance `≥ δ` from the integers, `‖e(x) - 1‖ ≥ 2 sin(π δ)`. -/
theorem two_sin_le_norm_e_sub_one (δ x : ℝ) (hδ : 0 ≤ δ) (hx : FarInt δ x) :
    2 * Real.sin (Real.pi * δ) ≤ ‖e x - 1‖ := by
  have hy := abs_sub_round x
  have hxy : e x = e (x - round x) := by
    have h := Exc.e_add_int (x - round x) (round x)
    rw [sub_add_cancel] at h
    exact h
  rw [hxy, ModelMajor.norm_e_sub_one]
  have h2 := sin_le_abs_sin δ (x - round x) hδ hy (hx (round x))
  linarith

/-- The geometric sum `F(x) = ∑_{d<g} e(d x)` satisfies `‖F(x)‖ sin(π δ) ≤ 1` away from the
integers. -/
theorem norm_geom_mul_sin_le (g : ℕ) (δ x : ℝ) (hδ : 0 ≤ δ) (hx : FarInt δ x) :
    ‖∑ d ∈ range g, e ((d : ℝ) * x)‖ * Real.sin (Real.pi * δ) ≤ 1 := by
  have hz : ‖e x‖ = 1 := ModelMajor.norm_e x
  have hF : ∑ d ∈ range g, e ((d : ℝ) * x) = ∑ d ∈ range g, e x ^ d :=
    Finset.sum_congr rfl (fun d _ => ModelMajor.e_nat_mul d x)
  have hmul : (∑ d ∈ range g, e x ^ d) * (e x - 1) = e x ^ g - 1 := geom_sum_mul (e x) g
  have hn : ‖∑ d ∈ range g, e x ^ d‖ * ‖e x - 1‖ ≤ 2 := by
    rw [← norm_mul, hmul]
    calc ‖e x ^ g - 1‖ ≤ ‖e x ^ g‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hz, one_pow, norm_one]; norm_num
  have h2 := two_sin_le_norm_e_sub_one δ x hδ hx
  rw [hF]
  have hF0 : 0 ≤ ‖∑ d ∈ range g, e x ^ d‖ := norm_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left h2 hF0]

/-- **The good-index bound.** For `g ≥ 43`, `b < g` and `x` at distance `≥ 1/(2g)` from every
integer: `‖f(x)‖ ≤ (7/10)(g - 1)`. -/
theorem norm_digitPoly_le_of_far (g b : ℕ) (hg : 43 ≤ g) (hb : b < g) (x : ℝ)
    (hx : FarInt (1 / (2 * (g : ℝ))) x) : ‖digitPoly g b x‖ ≤ 7 / 10 * ((g : ℝ) - 1) := by
  have hgR : (43 : ℝ) ≤ g := by exact_mod_cast hg
  have hδ : (0 : ℝ) ≤ 1 / (2 * (g : ℝ)) := by positivity
  have hsb := sin_bound (g : ℝ) hgR
  have hF := norm_geom_mul_sin_le g _ x hδ hx
  have hW : (0 : ℝ) < 7 / 10 * ((g : ℝ) - 1) - 1 := by linarith
  have hspos : 0 < Real.sin (Real.pi * (1 / (2 * (g : ℝ)))) := by
    by_contra hcon
    have hle : Real.sin (Real.pi * (1 / (2 * (g : ℝ)))) ≤ 0 := not_lt.mp hcon
    have := mul_le_mul_of_nonneg_right hle hW.le
    linarith
  have hFW : ‖∑ d ∈ range g, e ((d : ℝ) * x)‖ ≤ 7 / 10 * ((g : ℝ) - 1) - 1 := by
    by_contra hcon
    have hlt := not_le.mp hcon
    have := mul_lt_mul_of_pos_left hlt hspos
    nlinarith
  have hdp : digitPoly g b x = (∑ d ∈ range g, e ((d : ℝ) * x)) - e ((b : ℝ) * x) := by
    unfold digitPoly
    exact Finset.sum_erase_eq_sub (f := fun d : ℕ => e ((d : ℝ) * x)) (Finset.mem_range.2 hb)
  rw [hdp]
  calc ‖(∑ d ∈ range g, e ((d : ℝ) * x)) - e ((b : ℝ) * x)‖
      ≤ ‖∑ d ∈ range g, e ((d : ℝ) * x)‖ + ‖e ((b : ℝ) * x)‖ := norm_sub_le _ _
    _ ≤ (7 / 10 * ((g : ℝ) - 1) - 1) + 1 := by rw [ModelMajor.norm_e]; linarith
    _ = 7 / 10 * ((g : ℝ) - 1) := by ring

end DigitsPointwise

end Goldbach
