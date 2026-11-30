import GBLinnikWeilCentralBulkCore
import GBLinnikWeilPointCases
import Mathlib.Data.Nat.Sqrt

open Set Finset
namespace GBLinnikWeilLastTrial
open GBLinnikWeilAtanCertificate GBLinnikWeilTailMassNumerical
open GBLinnikWeilFastExp GBLinnikWeilPointData GBLinnikWeilJointShape
open GBLinnikWeilBracketEnclosure

def U : ℚ := 5/4
def S : ℚ := 1000000
def sqrtLo (x : ℚ) : ℚ := (Nat.sqrt ⌊S^2*x⌋₊ : ℚ)/S
def sqrtHi (x : ℚ) : ℚ := (Nat.sqrt ⌊S^2*x⌋₊+1 : ℚ)/S

theorem sqrtLo_sq {x : ℚ} (hx : 0 ≤ x) : (sqrtLo x)^2 ≤ x := by
  let z : ℕ := ⌊S^2*x⌋₊
  have hf : (z:ℚ) ≤ S^2*x := Nat.floor_le (by positivity)
  have hn : (Nat.sqrt z:ℚ)^2 ≤ (z:ℚ) := by exact_mod_cast Nat.sqrt_le' z
  unfold sqrtLo
  rw [div_pow]
  exact (div_le_iff₀ (show 0<S^2 by norm_num [S])).2 (by simpa only [z,mul_comm x (S^2)] using hn.trans hf)

theorem sqrtHi_sq {x : ℚ} (_hx : 0 ≤ x) : x ≤ (sqrtHi x)^2 := by
  let z : ℕ := ⌊S^2*x⌋₊
  have hf : S^2*x < (z:ℚ)+1 := Nat.lt_floor_add_one _
  have hn : (z:ℚ)+1 ≤ ((Nat.sqrt z:ℚ)+1)^2 := by
    exact_mod_cast Nat.succ_le_iff.mpr (Nat.lt_succ_sqrt' z)
  unfold sqrtHi
  rw [div_pow]
  exact (le_div_iff₀ (show 0<S^2 by norm_num [S])).2 (by rw [mul_comm]; exact (hf.trans_le hn).le)

def atanL (flag : Bool) : ℚ := if flag then 0.89605538457 else 0
def atanH (flag : Bool) : ℚ := if flag then 0.89605538458 else 0
def amplitude (flag : Bool) : ℚ := if flag then 0.79037652 else 1
def uval (flag : Bool) : ℚ := if flag then U else 0
def tPlus (T : ℚ) (flag : Bool) := -(piHi/2-atanL flag)*T
def tMinus (T : ℚ) (flag : Bool) := -(piHi/2+atanH flag)*T
def tDen (T : ℚ) := -2*piLo*T
def eval (T : ℚ) (flag : Bool) : ℚ :=
  down (amplitude flag * (PointUpper.lower (tPlus T flag) + PointUpper.lower (tMinus T flag)) /
    sqrtHi (1+PointUpper.upper (tDen T)))
def trial (T : ℚ) : ℚ := max 0 (max (eval T false) (eval T true))

theorem atan_both (flag : Bool) :
    (atanL flag:ℝ) ≤ Real.arctan (uval flag:ℝ) ∧ Real.arctan (uval flag:ℝ) ≤ (atanH flag:ℝ) := by
  cases flag
  · simp [atanL,atanH,uval]
  · exact grid_point_bound (x:=U) (l:=0.89605538457) (h:=0.89605538458)
      (by decide +kernel) 12 (by decide +kernel) (by decide +kernel)

def safe (T : ℚ) : Prop :=
  0 ≤ T ∧ tPlus T false ≤ 32 ∧ tMinus T false ≤ 32 ∧
    tPlus T true ≤ 32 ∧ tMinus T true ≤ 32 ∧ tDen T ≤ 32 ∧
    0 ≤ PointUpper.lower (tPlus T false) ∧ 0 ≤ PointUpper.lower (tMinus T false) ∧
    0 ≤ PointUpper.lower (tPlus T true) ∧ 0 ≤ PointUpper.lower (tMinus T true) ∧
    0 ≤ PointUpper.upper (tDen T)
instance (T : ℚ) : Decidable (safe T) := by unfold safe; infer_instance

theorem eval_spec {T : ℚ} (h : safe T) (flag : Bool) :
    (eval T flag:ℝ) ≤ maxJoint (U:ℝ) (T:ℝ) := by
  obtain ⟨ht,hPf,hMf,hPt,hMt,hDt,hPlf,hMlf,hPlt,hMlt,hUl⟩ := h
  have hp : tPlus T flag ≤ 32 := by cases flag <;> assumption
  have hm : tMinus T flag ≤ 32 := by cases flag <;> assumption
  have hpL : 0 ≤ PointUpper.lower (tPlus T flag) := by cases flag <;> assumption
  have hmL : 0 ≤ PointUpper.lower (tMinus T flag) := by cases flag <;> assumption
  have hT' : 0 ≤ (T:ℝ) := by exact_mod_cast ht
  have hP := exp_lower_wide hp (l:=PointUpper.lower (tPlus T flag)) le_rfl
  have hM := exp_lower_wide hm (l:=PointUpper.lower (tMinus T flag)) le_rfl
  have hD := exp_upper_wide hDt (h:=PointUpper.upper (tDen T)) le_rfl
  have hNum := numerator_lower hT' (atan_both flag).1 (atan_both flag).2 piH
    (by exact_mod_cast hP) (by exact_mod_cast hM)
  have eD : 0 ≤ sqrtHi (1+PointUpper.upper (tDen T)) := by
    unfold sqrtHi
    apply div_nonneg _ (by norm_num [S])
    positivity
  have hD' := denominator_upper (D:=(sqrtHi (1+PointUpper.upper (tDen T)):ℝ))
    hT' piL (by exact_mod_cast hD) (by exact_mod_cast eD)
    (by exact_mod_cast sqrtHi_sq (add_nonneg (by norm_num : (0:ℚ)≤1) hUl))
  have hB : 0 ≤ (uval flag:ℝ) := by cases flag <;> norm_num [uval,U]
  have hBU : (uval flag:ℝ) ≤ (U:ℝ) := by cases flag <;> norm_num [uval,U]
  have hA : 0 ≤ (amplitude flag:ℝ) := by cases flag <;> norm_num [amplitude]
  have hA4 : (amplitude flag:ℝ)^4*(1+(uval flag:ℝ)^2) ≤ 1 := by
    cases flag <;> norm_num [amplitude,uval,U]
  have hF := joint_lower_point hB hBU hA hA4 hNum
    (by exact_mod_cast add_nonneg hpL hmL) hD'
  have hh := (Rat.cast_le (K:=ℝ)).mpr (down_le (amplitude flag *
    (PointUpper.lower (tPlus T flag)+PointUpper.lower (tMinus T flag))/
      sqrtHi (1+PointUpper.upper (tDen T))))
  push_cast at hh
  exact hh.trans hF

theorem trial_nonneg (T : ℚ) : 0 ≤ trial T := le_max_left .. 

theorem trial_spec {T : ℚ} (h : safe T) : (trial T:ℝ) ≤ maxJoint (U:ℝ) (T:ℝ) := by
  unfold trial
  rw [Rat.cast_max,Rat.cast_max,Rat.cast_zero]
  exact max_le (by
    have hz := joint_le_maxJoint (T:=(T:ℝ)) (U:=(U:ℝ)) (u:=0) le_rfl (by norm_num [U])
    exact (show 0 ≤ GBLinnikWeilEndpoint.joint (T:ℝ) 0 by unfold GBLinnikWeilEndpoint.joint; positivity).trans hz)
    (max_le (eval_spec h false) (eval_spec h true))

theorem lower_nonneg {r : ℚ} (hr : r ≤ 0) : 0 ≤ PointUpper.lower r := by
  unfold PointUpper.lower
  split
  · exact le_rfl
  · rename_i h
    unfold GBLinnikWeilFastExp.bounds
    split
    · exact le_trans (by norm_num) (pos_spec (by assumption) (hr.trans (by norm_num))).1
    · have hn : 0 ≤ -r := by linarith
      have hx : -r ≤ 32 := by linarith [le_of_not_gt h]
      have H := pos_spec hn hx
      have hh : 0 ≤ ((pos (-r)).2:ℝ) := (Real.exp_nonneg _).trans H.2.2
      exact inv_nonneg.mpr (by exact_mod_cast hh)

theorem safe_of_nonnegative {T : ℚ} (h : 0 ≤ T) : safe T := by
  have hp (b : Bool) : tPlus T b ≤ 0 := by
    unfold tPlus
    apply mul_nonpos_of_nonpos_of_nonneg _ h
    cases b <;> norm_num [atanL,piHi]
  have hm (b : Bool) : tMinus T b ≤ 0 := by
    unfold tMinus
    apply mul_nonpos_of_nonpos_of_nonneg _ h
    cases b <;> norm_num [atanH,piHi]
  have hd : tDen T ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by norm_num [piLo]) h
  have hh := exp_upper_wide (hd.trans (by norm_num : (0:ℚ) ≤ 32))
    (h:=PointUpper.upper (tDen T)) le_rfl
  have hu := (Real.exp_nonneg _).trans hh
  exact ⟨h,(hp false).trans (by norm_num),(hm false).trans (by norm_num),
    (hp true).trans (by norm_num),(hm true).trans (by norm_num),hd.trans (by norm_num),
    lower_nonneg (hp false),lower_nonneg (hm false),lower_nonneg (hp true),lower_nonneg (hm true),
    by exact_mod_cast hu⟩

#print axioms safe_of_nonnegative
#print axioms trial_spec
end GBLinnikWeilLastTrial
