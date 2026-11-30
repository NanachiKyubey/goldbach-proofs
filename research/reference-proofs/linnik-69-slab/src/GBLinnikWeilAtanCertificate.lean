import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open Finset
namespace GBLinnikWeilAtanCertificate

noncomputable def term (x : ℝ) (n : ℕ) : ℝ := x^(2*n+1)/(↑(2*n+1):ℝ)
noncomputable def atanSum (x : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, (-1)^i * term x i

theorem term_anti {x : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1) : Antitone (term x) := by
  intro a b hab
  unfold term
  calc
    _ ≤ x^(2*a+1)/(↑(2*b+1):ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_of_le_one hx hx₁ (by omega)) (by positivity)
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact_mod_cast (show 2*a+1 ≤ 2*b+1 by omega)

theorem alternating_bounds {x : ℝ} (hx : 0 ≤ x) (hx₁ : x < 1) (n : ℕ) :
    atanSum x (2*n) ≤ Real.arctan x ∧ Real.arctan x ≤ atanSum x (2*n+1) := by
  have H := (Real.hasSum_arctan (x := x) (by simpa [Real.norm_eq_abs, abs_of_nonneg hx] using hx₁)).tendsto_sum_nat
  have H' : Filter.Tendsto (atanSum x) Filter.atTop (nhds (Real.arctan x)) := by
    change Filter.Tendsto (fun n => ∑ i ∈ range n, (-1)^i * term x i) Filter.atTop _
    simpa only [term, mul_div_assoc] using H
  exact ⟨(term_anti hx hx₁.le).alternating_series_le_tendsto H' n,
    (term_anti hx hx₁.le).tendsto_le_alternating_series H' n⟩

theorem reduce_near_one {x : ℝ} (hx : 0 ≤ x) :
    Real.arctan x = Real.pi/4 - Real.arctan ((1-x)/(1+x)) := by
  let y := (1-x)/(1+x)
  have hd : 0 < 1+x := by positivity
  have hxy : x*y < 1 := by
    dsimp [y]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hd).mpr
    nlinarith [sq_nonneg x]
  have hsum : x+y = 1-x*y := by
    dsimp [y]
    field_simp
    ring
  have hne : 1-x*y ≠ 0 := (sub_pos.mpr hxy).ne'
  have h := Real.arctan_add hxy
  rw [hsum, div_self hne, Real.arctan_one] at h
  linarith

theorem near_one_arg_bounds {x : ℝ} (hx : 1/2 ≤ x) (hx₁ : x ≤ 1) :
    0 ≤ (1-x)/(1+x) ∧ (1-x)/(1+x) ≤ 1/3 := by
  have hd : 0 < 1+x := by linarith
  exact ⟨div_nonneg (by linarith) hd.le, (div_le_iff₀ hd).mpr (by linarith)⟩

def qSum (x : ℚ) (n : ℕ) : ℚ :=
  ∑ i ∈ range n, (-1)^i * (x^(2*i+1)/(↑(2*i+1):ℚ))

theorem cast_qSum (x : ℚ) (n : ℕ) : (qSum x n : ℝ) = atanSum (x : ℝ) n := by
  simp [qSum, atanSum, term, Rat.cast_sum]

def bounds01 (πlo πhi : ℚ) (n : ℕ) (x : ℚ) : ℚ × ℚ :=
  if x ≤ 1/2 then (qSum x (2*n), qSum x (2*n+1))
  else let y := (1-x)/(1+x)
       (πlo/4-qSum y (2*n+1), πhi/4-qSum y (2*n))

theorem bounds01_spec {πlo πhi : ℚ} (hπlo : (πlo:ℝ) ≤ Real.pi)
    (hπhi : Real.pi ≤ (πhi:ℝ)) (n : ℕ) {x : ℚ} (hx : 0 ≤ x) (hx₁ : x ≤ 1) :
    (((bounds01 πlo πhi n x).1 : ℚ) : ℝ) ≤ Real.arctan (x:ℝ) ∧
      Real.arctan (x:ℝ) ≤ (((bounds01 πlo πhi n x).2 : ℚ) : ℝ) := by
  have hxR : 0 ≤ (x:ℝ) := by exact_mod_cast hx
  have hx₁R : (x:ℝ) ≤ 1 := by exact_mod_cast hx₁
  unfold bounds01
  split
  · rename_i h
    have hR : (x:ℝ) ≤ (1:ℝ)/2 := by
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr h
    simp only [cast_qSum]
    exact alternating_bounds hxR (by linarith) n
  · rename_i h
    have hh : (1:ℚ)/2 ≤ x := le_of_lt (lt_of_not_ge h)
    have hR : (1:ℝ)/2 ≤ (x:ℝ) := by
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hh
    rw [reduce_near_one hxR]
    obtain ⟨h₁,h₂⟩ := near_one_arg_bounds hR hx₁R
    have h := alternating_bounds h₁ (by linarith) n
    simp only [Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat, Rat.cast_add, cast_qSum, Rat.cast_one]
    constructor <;> linarith only [h.1,h.2,hπlo,hπhi]

def bounds (πlo πhi : ℚ) (n : ℕ) (x : ℚ) : ℚ × ℚ :=
  if x ≤ 1 then bounds01 πlo πhi n x
  else let b := bounds01 πlo πhi n x⁻¹
       (πlo/2-b.2, πhi/2-b.1)

theorem bounds_spec {πlo πhi : ℚ} (hπlo : (πlo:ℝ) ≤ Real.pi)
    (hπhi : Real.pi ≤ (πhi:ℝ)) (n : ℕ) {x : ℚ} (hx : 0 ≤ x) :
    (((bounds πlo πhi n x).1 : ℚ) : ℝ) ≤ Real.arctan (x:ℝ) ∧
      Real.arctan (x:ℝ) ≤ (((bounds πlo πhi n x).2 : ℚ) : ℝ) := by
  unfold bounds
  split
  · exact bounds01_spec hπlo hπhi n hx (by assumption)
  · rename_i h
    have h1 : 1 < x := lt_of_not_ge h
    have h1R : 1 < (x:ℝ) := by exact_mod_cast h1
    have hpos : 0 < (x:ℝ) := by linarith
    have h' := bounds01_spec hπlo hπhi n (inv_nonneg.mpr hx)
      (inv_le_one_of_one_le₀ h1.le)
    simp only [Rat.cast_inv, Real.arctan_inv_of_pos hpos] at h'
    simp only [Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat]
    constructor <;> linarith only [h'.1,h'.2,hπlo,hπhi]

def piLo : ℚ := 3.14159265358979323846
def piHi : ℚ := 3.14159265358979323847

theorem grid_point_bound {x l h : ℚ} (hx : 0 ≤ x) (n : ℕ)
    (hl : l ≤ (bounds piLo piHi n x).1) (hh : (bounds piLo piHi n x).2 ≤ h) :
    (l:ℝ) ≤ Real.arctan (x:ℝ) ∧ Real.arctan (x:ℝ) ≤ (h:ℝ) := by
  have hπl : (piLo : ℝ) ≤ Real.pi := by simpa [piLo] using Real.pi_gt_d20.le
  have hπh : Real.pi ≤ (piHi : ℝ) := by simpa [piHi] using Real.pi_lt_d20.le
  have hs := bounds_spec hπl hπh n hx
  exact ⟨((Rat.cast_le (K := ℝ)).mpr hl).trans hs.1, hs.2.trans ((Rat.cast_le (K := ℝ)).mpr hh)⟩

theorem arctan_large_sample :
    ((1.569112826701839 : ℚ) : ℝ) ≤ Real.arctan (594:ℝ) ∧
    Real.arctan (594:ℝ) ≤ ((1.569112826701841 : ℚ) : ℝ) := by
  have h := grid_point_bound (x := 594) (l := 1.569112826701839) (h := 1.569112826701841)
    (by decide +kernel) 10 (by decide +kernel) (by decide +kernel)
  simpa using h

theorem arctan_near_one_sample :
    ((0.643501108793283 : ℚ) : ℝ) ≤ Real.arctan ((3/4:ℚ):ℝ) ∧
    Real.arctan ((3/4:ℚ):ℝ) ≤ ((0.643501108793285 : ℚ) : ℝ) :=
  grid_point_bound (by decide +kernel) 10 (by decide +kernel) (by decide +kernel)

#print axioms grid_point_bound
#print axioms arctan_large_sample
#print axioms arctan_near_one_sample
#print axioms bounds_spec
#print axioms alternating_bounds
#print axioms reduce_near_one
#print axioms near_one_arg_bounds
end GBLinnikWeilAtanCertificate
