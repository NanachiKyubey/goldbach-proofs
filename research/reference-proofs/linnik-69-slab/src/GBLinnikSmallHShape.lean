import GBLinnikSmallScalar
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Order.OrderClosed

open Real Set
noncomputable section
namespace GBLinnikSmallHShape

def a0 : ℝ := 1/(Real.pi*Real.exp 1)
def c0 : ℝ := (√(2*Real.exp 1))⁻¹
def split (d : ℝ) : ℝ := 1/(2*d)
def early (t : ℝ) : ℝ := c0/√(max a0 t)
def late (d t : ℝ) : ℝ := √d * Real.exp (-(d*t))
def P (d t : ℝ) : ℝ := if t≤split d then early t else late d t
def H (d t : ℝ) : ℝ := P d t + Real.exp (-(Real.pi/2)*max 0 t)

lemma a0_pos : 0<a0 := by unfold a0; positivity
lemma c0_pos : 0<c0 := by unfold c0; positivity
lemma split_pos {d : ℝ} (hd : 0<d) : 0<split d := by unfold split; positivity

lemma a0_le_split {d : ℝ} (hd : 0<d) (hd' : d≤Real.pi/2) : a0≤split d := by
  unfold a0 split
  apply one_div_le_one_div_of_le (by positivity)
  have hl : Real.pi ≤ Real.pi*Real.exp 1 := by
    exact le_mul_of_one_le_right Real.pi_pos.le ((by norm_num : (1:ℝ)≤2).trans Real.exp_one_gt_two.le)
  linarith

lemma early_le {t : ℝ} (ht : 0<t) : early t≤c0/√t := by
  unfold early
  apply div_le_div_of_nonneg_left c0_pos.le (Real.sqrt_pos.2 ht)
  exact Real.sqrt_le_sqrt (le_max_right ..)

lemma early_zero : early 0=√(Real.pi/2) := by
  unfold early
  rw [max_eq_left a0_pos.le]
  apply (sq_eq_sq₀ (by positivity [c0_pos,a0_pos]) (Real.sqrt_nonneg _)).mp
  unfold c0 a0
  rw [div_pow, inv_pow, Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),div_div_eq_mul_div]
  field_simp [Real.pi_ne_zero,(Real.exp_pos 1).ne']
  rw [Real.sq_sqrt (by positivity)]; ring

lemma exp_sq_neg_half : (Real.exp (-(1/2:ℝ)))^2 = (Real.exp 1)⁻¹ := by
  rw [←Real.exp_nat_mul,show (↑(2:ℕ):ℝ)*(-(1/2):ℝ) = -1 by norm_num,Real.exp_neg]

lemma at_split {d : ℝ} (hd : 0<d) (hd' : d≤Real.pi/2) : early (split d)=late d (split d) := by
  unfold early late
  rw [max_eq_right (a0_le_split hd hd')]
  apply (sq_eq_sq₀ (by positivity [c0_pos,split_pos hd]) (by positivity)).mp
  unfold c0
  rw [div_pow,inv_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (split_pos hd).le,
    mul_pow,Real.sq_sqrt hd.le]
  have h : -(d*split d)= -(1/2:ℝ) := by unfold split; field_simp [hd.ne']
  rw [h,exp_sq_neg_half]
  unfold split
  field_simp [(Real.exp_pos 1).ne',hd.ne']

lemma early_cont : Continuous early := by
  unfold early
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro t
  exact (Real.sqrt_pos.2 (a0_pos.trans_le (le_max_left ..))).ne'

lemma early_antitone : Antitone early := by
  intro x y hxy
  unfold early
  apply div_le_div_of_nonneg_left c0_pos.le
    (Real.sqrt_pos.2 (a0_pos.trans_le (le_max_left ..)))
  exact Real.sqrt_le_sqrt (max_le_max_left _ hxy)

lemma late_antitone {d : ℝ} (hd : 0≤d) : Antitone (late d) := by
  intro x y hxy
  unfold late
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  rw [Real.exp_le_exp]
  exact neg_le_neg (mul_le_mul_of_nonneg_left hxy hd)

lemma P_cont {d : ℝ} (hd : 0<d) (hd' : d≤Real.pi/2) : Continuous (P d) := by
  unfold P
  apply Continuous.if_le early_cont (by unfold late; fun_prop) continuous_id continuous_const
  intro t h
  change t=split d at h
  rw [h,at_split hd hd']

lemma P_antitone {d : ℝ} (hd : 0<d) (hd' : d≤Real.pi/2) : Antitone (P d) := by
  intro x y hxy
  unfold P
  by_cases hy : y≤split d
  · rw [ite_eq_left (hxy.trans hy),ite_eq_left hy]
    exact early_antitone hxy
  · rw [ite_eq_right hy]
    by_cases hx : x≤split d
    · rw [ite_eq_left hx]
      have hh := (late_antitone hd.le) (le_of_not_ge hy)
      rw [← at_split hd hd'] at hh
      exact hh.trans (early_antitone hx)
    · rw [ite_eq_right hx]
      exact late_antitone hd.le hxy

lemma H_cont {d : ℝ} (hd : 0<d) (hd' : d≤Real.pi/2) : Continuous (H d) := by
  unfold H
  exact (P_cont hd hd').add (by fun_prop)

lemma H_antitone {d : ℝ} (hd : 0<d) (hd' : d≤Real.pi/2) : Antitone (H d) := by
  intro x y hxy
  unfold H
  apply add_le_add (P_antitone hd hd' hxy)
  rw [Real.exp_le_exp]
  exact mul_le_mul_of_nonpos_left (max_le_max_left _ hxy) (by linarith [Real.pi_pos])

lemma H_nonneg (d t : ℝ) : 0≤H d t := by
  unfold H P
  split
  · unfold early; positivity [c0_pos.le]
  · unfold late; positivity

lemma H_zero {d : ℝ} (hd : 0<d) : H d 0≤23/10 := by
  unfold H P
  rw [ite_eq_left (split_pos hd).le,early_zero,max_self,mul_zero,Real.exp_zero]
  have hπ : Real.pi ≤ 3.142 := Real.pi_lt_d6.le.trans (by norm_num)
  have hs : √(Real.pi/2) ≤ 1.3 := (Real.sqrt_le_iff).2 ⟨by norm_num,by linarith⟩
  linarith

lemma unconstrained {z t : ℝ} (hz : 0≤z) (ht : 0<t) :
    √z*Real.exp (-(z*t))≤c0/√t := by
  apply (sq_le_sq₀ (by positivity) (by positivity [c0_pos.le])).mp
  unfold c0
  rw [mul_pow,Real.sq_sqrt hz,←Real.exp_nat_mul,div_pow,inv_pow,
    Real.sq_sqrt (by positivity),Real.sq_sqrt ht.le]
  have h1 := Real.add_one_le_exp (2*z*t-1)
  have h2 : (2*z*t) * Real.exp 1 * Real.exp ((↑(2:ℕ):ℝ)*-(z*t)) ≤ 1 := by
    have h3 := mul_le_mul_of_nonneg_right (show 2*z*t≤Real.exp (2*z*t-1) by linarith) (Real.exp_nonneg (1+(↑(2:ℕ):ℝ)*-(z*t)))
    have he : Real.exp (2*z*t-1)*Real.exp (1+(↑(2:ℕ):ℝ)*-(z*t)) = 1 := by
      rw [←Real.exp_add,show 2*z*t-1+(1+(↑(2:ℕ):ℝ)*-(z*t))=0 by push_cast; ring,Real.exp_zero]
    have h4 := h3.trans_eq he
    rw [Real.exp_add] at h4
    simpa only [mul_assoc] using h4
  apply (le_div_iff₀ ht).2
  rw [←one_div]
  apply (le_div_iff₀ (by positivity : 0<2*Real.exp 1)).2
  nlinarith only [h2]

lemma late_dom {d z t : ℝ} (hd : 0<d) (hz : d≤z) (ht : split d≤t) :
    √z*Real.exp (-(z*t))≤late d t := by
  have hzz := hd.trans_le hz
  have hprod : z/d>0 := div_pos hzz hd
  have hi : 1/d ≤ 2*t := by
    unfold split at ht
    rw [show (1:ℝ)/(2*d)=(1/d)/2 by ring, div_le_iff₀ (by norm_num : (0:ℝ)<2)] at ht
    linarith
  have hl := Real.log_le_sub_one_of_pos hprod
  have hL : Real.log (z/d) ≤ 2*t*(z-d) := by
    calc
      _ ≤ z/d-1 := hl
      _ = (1/d)*(z-d) := by field_simp [hd.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr hz)
  have hE := Real.exp_le_exp.mpr hL
  rw [Real.exp_log hprod] at hE
  have hN := mul_le_mul_of_nonneg_right hE (Real.exp_nonneg (-(2*z*t)))
  rw [←Real.exp_add,show 2*t*(z-d)+ -(2*z*t) = -(2*d*t) by ring] at hN
  unfold late
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  -- Square both sides and cancel positive d.
  rw [mul_pow,mul_pow,Real.sq_sqrt hzz.le,Real.sq_sqrt hd.le,←Real.exp_nat_mul,←Real.exp_nat_mul]
  have hl' := mul_le_mul_of_nonneg_right hN hd.le
  have hc : z/d*Real.exp (-(2*z*t))*d = z*Real.exp (-(2*z*t)) := by field_simp [hd.ne']
  rw [hc] at hl'
  convert hl' using 1 <;> try ring
  all_goals congr 2 <;> push_cast <;> ring

lemma early_cap : early a0 = √(Real.pi/2) := by
  unfold early
  rw [max_self]
  exact (by simpa only [early,max_eq_left a0_pos.le] using early_zero)

lemma P_dominates {d z t : ℝ} (hd : 0<d) (hz : d≤z) (hz' : z≤Real.pi/2) (ht : 0≤t) :
    √z*Real.exp (-(z*t))≤P d t := by
  unfold P
  by_cases hT : t≤split d
  · rw [ite_eq_left hT]
    by_cases ht0 : t≤a0
    · unfold early
      rw [max_eq_left ht0]
      have hC : c0/√a0 = √(Real.pi/2) := by
        simpa only [early,max_self] using early_cap
      rw [hC]
      have hE := Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg (hd.trans_le hz).le ht] :
        -(z*t)≤0)
      exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) hE).trans (Real.sqrt_le_sqrt hz')
    · unfold early
      rw [max_eq_right (le_of_not_ge ht0)]
      exact unconstrained (hd.le.trans hz) (a0_pos.trans (lt_of_not_ge ht0))
  · rw [ite_eq_right hT]
    exact late_dom hd hz (le_of_not_ge hT)

#print axioms H_cont
#print axioms H_antitone
#print axioms unconstrained
end GBLinnikSmallHShape
