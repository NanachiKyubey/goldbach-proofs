import GBLinnikSmallHShape
import GBLinnikWeilJointShape
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open Real Set
noncomputable section
namespace GBLinnikSmallJoint
open GBLinnikSmallHShape GBLinnikWeilJointShape GBLinnikWeilEndpoint GBLinnikWeilExponentialTail

def delta (U : ℝ) : ℝ := Real.pi/2-Real.arctan U

lemma delta_pos (U : ℝ) : 0<delta U := sub_pos.mpr (Real.arctan_lt_pi_div_two _)
lemma delta_le {U : ℝ} (hU : 0≤U) : delta U≤Real.pi/2 := sub_le_self _ (Real.arctan_nonneg.mpr hU)

lemma delta_ge {U : ℝ} (hU : 0<U) : 1/(U+1) ≤ delta U := by
  have h := arctan_lower (show 0≤U⁻¹ by positivity)
  rw [Real.arctan_inv_of_pos hU] at h
  have hEq : U⁻¹/(1+U⁻¹) = 1/(U+1) := by
    field_simp [hU.ne', show U+1≠0 by positivity] <;> ring
  rw [hEq] at h
  exact h

lemma shape_sq (u : ℝ) : (shape u)^2=(√(1+u^2))⁻¹ := by
  unfold shape
  rw [←Real.exp_nat_mul]
  have he : (↑(2:ℕ):ℝ)*(-(1/4)*Real.log (1+u^2)) =
      -(Real.log (1+u^2)/2) := by push_cast; ring
  rw [he,Real.exp_neg,Real.exp_half,Real.exp_log (by positivity)]

lemma shape_le_one (u : ℝ) : shape u≤1 := by
  unfold shape
  apply Real.exp_le_one_iff.mpr
  have h : 0≤Real.log (1+u^2) := Real.log_nonneg (by linarith [sq_nonneg u])
  linarith

lemma shape_bound {u : ℝ} (hu : 0≤u) : shape u ≤ √(delta u) := by
  have ht : 0≤shape u := by unfold shape; positivity
  apply (sq_le_sq₀ ht (Real.sqrt_nonneg _)).mp
  rw [shape_sq,Real.sq_sqrt (delta_pos u).le]
  have hE : (√(1+u^2))⁻¹ = Real.sin (delta u) := by
    unfold delta
    rw [Real.sin_pi_div_two_sub,Real.arctan_eq_arccos hu,
      Real.cos_arccos (le_trans (by norm_num) (show 0≤(√(1+u^2))⁻¹ by positivity)) (by
        apply inv_le_one_of_one_le₀
        exact (Real.le_sqrt (by norm_num) (by positivity)).2 (by linarith [sq_nonneg u]))]
  rw [hE]
  exact (Real.sin_le (delta_pos u).le)

theorem dominates_joint {U u t : ℝ} (hu : 0≤u) (hU : u≤U) (ht : 0≤t) :
    joint t u ≤ H (delta U) t := by
  have hδ : delta U≤delta u := sub_le_sub_left (Real.arctan_mono hU) _
  have hδp : delta u≤π/2 := delta_le hu
  rw [joint_eq_shape_envelope]
  unfold envelope num
  have hS : 0≤shape u := by unfold shape; positivity
  have hDen : 1≤den t := by
    unfold den
    exact (Real.le_sqrt (by norm_num) (by positivity)).2 (by linarith [Real.exp_pos (-2*π*t)])
  have hNN : 0≤Real.exp (-(delta u)*t)+Real.exp (-(π-delta u)*t) := by positivity
  have hx : (Real.exp (-(delta u)*t)+Real.exp (-(π-delta u)*t))/den t ≤
      Real.exp (-(delta u)*t)+Real.exp (-(π-delta u)*t) := by
    simpa using div_le_div_of_nonneg_left hNN (by norm_num : (0:ℝ)<1) hDen
  have hJ := P_dominates (delta_pos U) hδ hδp ht
  have hTail : Real.exp (-(π-delta u)*t)≤Real.exp (-(π/2)*t) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (by linarith) ht
  calc
    _ ≤ shape u*(Real.exp (-(delta u)*t)+Real.exp (-(π-delta u)*t)) :=
      mul_le_mul_of_nonneg_left hx hS
    _ = shape u*Real.exp (-(delta u)*t)+shape u*Real.exp (-(π-delta u)*t) := by ring
    _ ≤ _ := by
      unfold H
      rw [max_eq_right ht]
      apply add_le_add
      · exact (mul_le_mul_of_nonneg_right (shape_bound hu) (Real.exp_pos _).le).trans (by
          simpa only [neg_mul, ←neg_mul] using hJ)
      · exact (mul_le_of_le_one_left (Real.exp_pos _).le (shape_le_one u)).trans hTail

theorem dominates_maxJoint {U t : ℝ} (hU : 0≤U) (ht : 0≤t) :
    maxJoint U t ≤ H (delta U) t := by
  unfold maxJoint
  refine csSup_le (s := joint t '' Icc 0 U) ⟨joint t 0,⟨0,⟨le_rfl,hU⟩,rfl⟩⟩ ?_
  rintro x ⟨u,hu,rfl⟩
  exact dominates_joint hu.1 hu.2 ht

#print axioms dominates_maxJoint
end GBLinnikSmallJoint
