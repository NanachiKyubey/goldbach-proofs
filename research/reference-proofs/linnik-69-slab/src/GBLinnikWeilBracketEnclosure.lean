import GBLinnikWeilJointIntervals
import GBLinnikWeilOptimizer

open Set
namespace GBLinnikWeilBracketEnclosure
open GBLinnikWeilJointShape GBLinnikWeilEndpoint GBLinnikWeilExponentialTail
open GBLinnikWeilOptimizer GBLinnikWeilJointIntervals

theorem max_joint_bracket {U T a b A E D : ℝ} (hT : 0 < T) (ha₀ : 0 ≤ a)
    (hab : a ≤ b) (hbU : b ≤ U) (ha : 0 ≤ F T a)
    (hb : b = U ∨ (0 < b ∧ F T b ≤ 0))
    (hA : 0 ≤ A) (hA4 : 1 ≤ A^4*(1+a^2))
    (hE : num (Real.pi/2-Real.arctan b) T ≤ E) (hD : 0 < D) (hden : D ≤ den T) :
    maxJoint U T ≤ A*E/D := by
  obtain ⟨u,hu,he⟩ := maximizing_bracket hT ha₀ hab hbU ha hb
  rw [he]
  exact joint_cell hT.le ha₀ hu hA hA4 hE hD hden

theorem max_joint_small {U T E D : ℝ} (hU : 0 ≤ U) (hT : 0 ≤ T)
    (hT₂ : 2*T^2 ≤ 1) (hE : num (Real.pi/2) T ≤ E)
    (hD : 0 < D) (hden : D ≤ den T) :
    maxJoint U T ≤ E/D := by
  rw [small_T_zero_max hT hT₂ hU]
  have hE' : num (Real.pi/2-Real.arctan 0) T ≤ E := by simpa using hE
  simpa using joint_cell (u:=0) (a:=0) (b:=0) (A:=1) hT le_rfl
    ⟨le_rfl,le_rfl⟩ (by norm_num) (by norm_num) hE' hD hden

theorem shape_ge_of_fourth {a A : ℝ} (hA : 0 ≤ A) (h : A^4*(1+a^2) ≤ 1) :
    A ≤ shape a := by
  by_contra! hh
  have ht := pow_lt_pow_left₀ hh (shape_nonneg a) (by decide : (4:ℕ) ≠ 0)
  have hw := mul_lt_mul_of_pos_right ht (show 0 < 1+a^2 by positivity)
  rw [shape_fourth] at hw
  exact (not_lt_of_ge h) hw

theorem joint_lower_point {T U b A E D : ℝ} (hb : 0 ≤ b) (hbU : b ≤ U)
    (hA : 0 ≤ A) (hA4 : A^4*(1+b^2) ≤ 1)
    (hE : E ≤ num (Real.pi/2-Real.arctan b) T) (hE₀ : 0 ≤ E) (hD : den T ≤ D) :
    A*E/D ≤ maxJoint U T := by
  apply le_trans _ (joint_le_maxJoint hb hbU)
  rw [joint_eq_shape_envelope,envelope,← mul_div_assoc]
  have hd : 0 < den T := (by unfold den; positivity)
  have h := mul_le_mul (shape_ge_of_fourth hA hA4) hE hE₀ (shape_nonneg b)
  exact (div_le_div_of_nonneg_left (mul_nonneg hA hE₀) hd hD).trans
    (div_le_div_of_nonneg_right h hd.le)

theorem numerator_lower {T b aL aH p e₁ e₂ : ℝ} (hT : 0 ≤ T)
    (haL : aL ≤ Real.arctan b) (haH : Real.arctan b ≤ aH) (hp : Real.pi ≤ p)
    (he₁ : e₁ ≤ Real.exp (-(p/2-aL)*T)) (he₂ : e₂ ≤ Real.exp (-(p/2+aH)*T)) :
    e₁+e₂ ≤ num (Real.pi/2-Real.arctan b) T := by
  unfold num
  refine add_le_add (he₁.trans (Real.exp_le_exp.mpr ?_))
    (he₂.trans (Real.exp_le_exp.mpr ?_))
  · exact mul_le_mul_of_nonneg_right (by linarith) hT
  · exact mul_le_mul_of_nonneg_right (by linarith) hT

theorem denominator_upper {T p r D : ℝ} (hT : 0 ≤ T) (hp : p ≤ Real.pi)
    (hr : Real.exp (-2*p*T) ≤ r) (hD : 0 ≤ D) (hsq : 1+r ≤ D^2) : den T ≤ D := by
  unfold den
  apply (Real.sqrt_le_iff).2
  refine ⟨hD,?_⟩
  have h := (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (show -2*Real.pi ≤ -2*p by linarith) hT)).trans hr
  exact (add_le_add le_rfl h).trans hsq

#print axioms max_joint_bracket
#print axioms max_joint_small
#print axioms joint_lower_point
end GBLinnikWeilBracketEnclosure
