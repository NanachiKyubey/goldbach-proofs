import GBLinnikLaplaceTail
import Mathlib.Tactic.IntervalCases
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open MeasureTheory
namespace GBLinnikCompactL1
open GBLinnikLaplaceTail

/-- A rational interval certificate can use two doublings of the elementary
cosine lower bound, with nonnegative-part clipping between doublings. -/
def dbl (x : ℝ) := 2*(max 0 x)^2-1

theorem dbl_mono : Monotone dbl := by
  intro x y h
  unfold dbl
  have h' := pow_le_pow_left₀ (le_max_left 0 x) (max_le_max_left 0 h) 2
  linarith

theorem dbl_cos {t : ℝ} (h : 0 ≤ Real.cos t) : dbl (Real.cos t) = Real.cos (2*t) := by
  simp [dbl, max_eq_right h, Real.cos_two_mul]

attribute [local irreducible] Real.cos
theorem cos_lower {d D : ℝ} (hd : |d| ≤ D) (hD : D ≤ 1/2) :
    dbl (dbl (1-(3.141593*D/2)^2/2)) ≤ Real.cos (2*Real.pi*d) := by
  have hD0 := (abs_nonneg d).trans hd
  have hp := Real.pi_pos
  have hp' := Real.pi_lt_d6
  have ha : |Real.pi*d/2| ≤ 3.141593*D/2 := by
    rw [abs_div, abs_mul, abs_of_pos hp, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul hp'.le hd (abs_nonneg d) (by norm_num)) (by norm_num)
  have hc : 1-(3.141593*D/2)^2/2 ≤ Real.cos (Real.pi*d/2) := by
    have h := pow_le_pow_left₀ (abs_nonneg _) ha 2
    rw [sq_abs] at h
    exact le_trans (by linarith) Real.one_sub_sq_div_two_le_cos
  have hd' := abs_le.mp (hd.trans hD)
  have hl : Real.pi * (-(1/2:ℝ)) ≤ Real.pi*d := mul_le_mul_of_nonneg_left hd'.1 hp.le
  have hu : Real.pi*d ≤ Real.pi*(1/2:ℝ) := mul_le_mul_of_nonneg_left hd'.2 hp.le
  have hq : 0 ≤ Real.cos (Real.pi*d/2) := by
    refine Real.cos_nonneg_of_mem_Icc ⟨?_,?_⟩
    · linarith only [hl,hp]
    · linarith only [hu,hp]
  have hr : 0 ≤ Real.cos (Real.pi*d) := by
    refine Real.cos_nonneg_of_mem_Icc ⟨?_,?_⟩
    · linarith only [hl]
    · linarith only [hu]
  have e₁ := (dbl_cos hq).trans (congrArg Real.cos (show (2:ℝ)*(Real.pi*d/2)=Real.pi*d by ring))
  have e₂ := (dbl_cos hr).trans (congrArg Real.cos (show (2:ℝ)*(Real.pi*d)=2*Real.pi*d by ring))
  exact ((dbl_mono (dbl_mono hc))).trans_eq ((congrArg dbl e₁).trans e₂)

theorem numerator_sq (a v : ℝ) :
    ‖Complex.exp (u a v)-1‖^2 =
    Real.exp a ^2 + 1 - 2*Real.exp a*Real.cos (2*Real.pi*v) := by
  rw [← Complex.normSq_eq_norm_sq]
  have hr : (u a v).re = a := by simp [u,Complex.mul_re]
  have hi : (u a v).im = -(2*Real.pi*v) := by simp [u,Complex.mul_im]
  rw [Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
    sub_zero, Complex.exp_re, Complex.exp_im, hr, hi, Real.cos_neg, Real.sin_neg]
  have h := Real.sin_sq_add_cos_sq (2*Real.pi*v)
  linear_combination Real.exp a ^2 * h

theorem denom_factor (a v : ℝ) :
    ‖u a v‖^2 = a^2 + (2*Real.pi*v)^2 := by
  rw [← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply, u, Complex.mul_re, Complex.mul_im, ← pow_two]

theorem denom_lower (v d : ℝ) (hd : 0 ≤ d) (hv : d ≤ |v|) :
    (6/5:ℝ)^2 + (2*3.141592*d)^2 ≤ ‖u (6/5) v‖^2 := by
  rw [denom_factor, ← sq_abs (2*Real.pi*v), abs_mul,
    abs_of_nonneg (show 0 ≤ 2*Real.pi from by positivity)]
  have hπ := Real.pi_gt_d6
  have h := mul_le_mul (show (2*3.141592:ℝ) ≤ 2*Real.pi by linarith) hv hd
    (show 0 ≤ 2*Real.pi from by positivity)
  exact add_le_add_right (pow_le_pow_left₀ (mul_nonneg (by norm_num) hd) h 2) _

theorem numerator_upper {v D : ℝ} {m : ℤ} (hd : |v-(m:ℝ)| ≤ D) (hD : D ≤ 1/2) :
    ‖Complex.exp (u (6/5) v)-1‖^2 ≤
      (3.32013-1)^2 + 2*3.32013*(1-dbl (dbl (1-(3.141593*D/2)^2/2))) := by
  have hcos := cos_lower hd hD
  have harg : 2*Real.pi*(v-(m:ℝ)) = 2*Real.pi*v-(m:ℝ)*(2*Real.pi) := by ring
  rw [harg, Real.cos_sub_int_mul_two_pi] at hcos
  have h₁ : (1:ℝ) ≤ Real.exp (6/5) := Real.one_le_exp (by norm_num)
  have h₂ := exp_six_fifths_le
  have h₃ := pow_le_pow_left₀ (sub_nonneg.mpr h₁) (sub_le_sub_right h₂ 1) 2
  have h₄ : 0 ≤ 1-Real.cos (2*Real.pi*v) := sub_nonneg.mpr (Real.cos_le_one _)
  have hh := mul_le_mul (show 2*Real.exp (6/5) ≤ 2*3.32013 by linarith)
    (sub_le_sub_left hcos 1) h₄ (by norm_num : (0:ℝ) ≤ 2*3.32013)
  rw [numerator_sq]
  linarith only [h₃,hh]

/-- Exact arithmetic certificate for a single frequency bin. All inputs other
than the analytic frequency can be rational. -/
theorem cell_bound {v D d₀ d₁ d₂ B : ℝ} {m : ℤ}
    (hD : D ≤ 1/2) (hd : |v-(m:ℝ)| ≤ D)
    (h₀ : 0 ≤ d₀) (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂) (hB : 0 ≤ B)
    (hv₀ : d₀ ≤ |v|) (hv₁ : d₁ ≤ |v-1|) (hv₂ : d₂ ≤ |v+1|)
    (hcheck : (2*3.141593^2)^2 *
      ((3.32013-1)^2 + 2*3.32013*(1-dbl (dbl (1-(3.141593*D/2)^2/2)))) ≤
      B^2 * ((6/5)^2+(2*3.141592*d₀)^2) *
      ((6/5)^2+(2*3.141592*d₁)^2) * ((6/5)^2+(2*3.141592*d₂)^2)) :
    ‖kernel (6/5) v‖ ≤ B := by
  have h₀' := denom_lower v d₀ h₀ hv₀
  have h₁' := denom_lower (v-1) d₁ h₁ hv₁
  have h₂' := denom_lower (v+1) d₂ h₂ hv₂
  have hu₁ : u (6/5) v + c = u (6/5) (v-1) := by
    unfold u c
    push_cast
    ring
  have hu₂ : u (6/5) v - c = u (6/5) (v+1) := by
    unfold u c
    push_cast
    ring
  have hnum := numerator_upper hd hD
  have hπ : (2*Real.pi^2)^2 ≤ (2*3.141593^2)^2 := by
    have hp := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d6.le 2
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 2)) 2
  have hnum' := mul_le_mul hπ hnum (sq_nonneg _) (sq_nonneg _)
  have hden := mul_le_mul
      (mul_le_mul (mul_le_mul_of_nonneg_left h₀' (sq_nonneg B)) h₁' (by positivity) (by positivity))
      h₂' (by positivity) (by positivity)
  have hden0 : 0 < ‖u (6/5) v*(u (6/5) v+c)*(u (6/5) v-c)‖^2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (denom_ne_zero _ _ (by norm_num)))
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) hB
  unfold kernel
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    div_pow, mul_pow]
  apply (div_le_iff₀ hden0).2
  refine hnum'.trans (hcheck.trans ?_)
  rw [norm_mul, norm_mul, hu₁, hu₂, mul_pow, mul_pow]
  nlinarith only [hden]

#print axioms cell_bound
#print axioms cos_lower
#print axioms numerator_sq
end GBLinnikCompactL1
