import GBLinnikWeilExpCertificate
import GBLinnikWeilAtanCertificate
import Mathlib.Analysis.Complex.Trigonometric
namespace GBLinnikWeilTanhCertificate
open GBLinnikWeilExpCertificate

theorem tanh_form (x : ℝ) :
    Real.tanh x = (1-Real.exp (-2*x))/(1+Real.exp (-2*x)) := by
  rw [Real.tanh_eq, show -2*x = -(x+x) by ring, Real.exp_neg, Real.exp_neg, Real.exp_add]
  have h := (Real.exp_pos x).ne'
  have h' : Real.exp x + (Real.exp x)⁻¹ ≠ 0 := by positivity
  have h'' : 1 + (Real.exp x * Real.exp x)⁻¹ ≠ 0 := by positivity
  field_simp [h,h',h'']

theorem bracket {x eLo eHi : ℝ} (heLo : 0 ≤ eLo)
    (heL : eLo ≤ Real.exp (-2*x)) (heH : Real.exp (-2*x) ≤ eHi) :
    (1-eHi)/(1+eHi) ≤ Real.tanh x ∧
      Real.tanh x ≤ (1-eLo)/(1+eLo) := by
  have hp : 0 < Real.exp (-2*x) := Real.exp_pos _
  have hq : 0 ≤ eHi := hp.le.trans heH
  rw [tanh_form]
  constructor
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [heH]
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [heL]

/-- Check a sign certificate at a bisection waypoint using outward
bounds on the arctangent-expression argument and on its exponentials. -/
theorem sign_box {T u x xlo xhi elo ehi : ℝ}
    (hT : 0 ≤ T) (hxlo : xlo ≤ x) (hxhi : x ≤ xhi) (he : 0 ≤ elo)
    (hel : elo ≤ Real.exp (-2*xhi)) (heh : Real.exp (-2*xlo) ≤ ehi) :
    2*T*((1-ehi)/(1+ehi))-u ≤ 2*T*Real.tanh x-u ∧
      2*T*Real.tanh x-u ≤ 2*T*((1-elo)/(1+elo))-u := by
  have hl := hel.trans (Real.exp_le_exp.mpr (show -2*xhi ≤ -2*x by linarith))
  have hh := (Real.exp_le_exp.mpr (show -2*x ≤ -2*xlo by linarith)).trans heh
  obtain ⟨hl',hh'⟩ := bracket he hl hh
  constructor
  · exact sub_le_sub_right (mul_le_mul_of_nonneg_left hl' (by positivity)) u
  · exact sub_le_sub_right (mul_le_mul_of_nonneg_left hh' (by positivity)) u

/-- The bisection update is valid even when a test only certifies a
non-strict sign, provided the analytic derivative has strict signs off root. -/
theorem retain_root {F : ℝ → ℝ} {a b m root low high : ℝ}
    (hab : root ∈ Set.Icc a b) (hm : m ∈ Set.Icc a b)
    (hleft : ∀ u ∈ Set.Icc a b, u < root → 0 < F u)
    (hright : ∀ u ∈ Set.Icc a b, root < u → F u < 0)
    (hlow : low ≤ F m) (hhigh : F m ≤ high) :
    (0 ≤ low → root ∈ Set.Icc m b) ∧ (high ≤ 0 → root ∈ Set.Icc a m) := by
  constructor
  · intro hl
    constructor
    · apply le_of_not_gt
      intro hgt
      exact (not_lt_of_ge (hl.trans hlow)) (hright m hm hgt)
    · exact hab.2
  · intro hh
    constructor
    · exact hab.1
    · apply le_of_not_gt
      intro hgt
      exact (not_lt_of_ge (hhigh.trans hh)) (hleft m hm hgt)

/-- A reproducible rational sign check strictly inside the optimizer domain. -/
theorem positive_sample :
    0 < 2*Real.tanh (Real.arctan (3/4:ℝ))-(3/4:ℝ) := by
  have hx := GBLinnikWeilAtanCertificate.grid_point_bound
    (x := 3/4) (l := 64/100) (h := 65/100)
    (by decide +kernel) 8 (by decide +kernel) (by decide +kernel)
  have hxL : (64/100:ℝ) ≤ Real.arctan (3/4:ℝ) := by norm_num at hx ⊢; exact hx.1
  have hxH : Real.arctan (3/4:ℝ) ≤ (65/100:ℝ) := by norm_num at hx ⊢; exact hx.2
  have he := (expFromChecked (x := -128/100) (l := 0) (h := 3/10)
    (n := 8) (m := 2) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
  have he' : Real.exp (-2*(64/100:ℝ)) ≤ (3/10:ℝ) := by
    norm_num at he ⊢
    exact he
  have hl := (sign_box (T := 1) (u := 3/4) (elo := 0)
    (by norm_num) hxL hxH (by norm_num) (Real.exp_pos _).le he').1
  norm_num at hl
  linarith

#print axioms positive_sample
#print axioms retain_root
#print axioms tanh_form
#print axioms sign_box
end GBLinnikWeilTanhCertificate
