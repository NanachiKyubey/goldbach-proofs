import GBLinnikE2Tail
import GBLinnikMajorAnalyticPoissonHeadEnergy

open MeasureTheory Real Set
noncomputable section
namespace GBLinnikE2FullZeroBudget
open GBLinnikE2Tail GBLinnikE2Jacobian GBLinnikE2ActualCover
open GBLinnikMajorAnalyticPoissonHead GBLinnikMajorAnalyticPoissonHeadEnergy
open GBLinnikMajorAnalyticPoissonActual GBLinnikMajorAnalyticRowsRepeated

lemma radius_eq : invB 1 = headRadius := by
  unfold invB headRadius
  rw [show (2:ℝ)*1 = (2:ℕ)*(1:ℝ) by norm_num, Real.exp_nat_mul]

lemma head_scalar {q : ℕ} [NeZero q] {U c : ℝ} (hU : 60≤U) (hc : 0≤c) (hc' : c≤32/15) :
    (81/100:ℝ)*(headB q c)^2 ≤ 2*U*(D q U 0)^2 := by
  have hD := six_le_D (q:=q) (c:=0) hU (by norm_num)
  have hq : 0<(q:ℝ) := by exact_mod_cast NeZero.pos q
  have hq1 : (1:ℝ)≤q := by exact_mod_cast NeZero.pos q
  have hT : headT+4 ≤ U := by linarith [headT_bounds.2]
  have ht0 : 0≤headT := by linarith [headT_bounds.1]
  have hlog := Real.log_le_log (show 0<(q:ℝ)*(headT+4) by positivity)
    (mul_le_mul_of_nonneg_left hT hq.le)
  have hlog0 : 0≤Real.log ((q:ℝ)*(headT+4)) := by
    apply Real.log_nonneg
    nlinarith [mul_nonneg (sub_nonneg.mpr hq1) (show 0≤headT+4 by linarith)]
  have h1 : 0≤headB q c := by
    unfold headB rowBudget
    rw [abs_of_nonneg ht0]
    linarith
  have h2 : headB q c ≤ 10*(D q U 0) := by
    unfold headB rowBudget D
    rw [abs_of_nonneg ht0]
    unfold D at hD
    linarith
  have h := pow_le_pow_left₀ h1 h2 2
  have H : (81:ℝ) ≤ 2*U := by linarith
  calc
    _ ≤ (81/100:ℝ)*(10*(D q U 0))^2 := mul_le_mul_of_nonneg_left h (by norm_num)
    _ = 81*(D q U 0)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right H (sq_nonneg _)

theorem symmetric_budget {q : ℕ} [NeZero q] {U c : ℝ}
    (hU : 60≤U) (hc : 0≤c) (hc' : c≤32/15)
    (f : ℝ → ℝ) (Fpos Fneg : ℝ → ℂ)
    (hI : IntervalIntegrable f volume (-U) U)
    (hHead : ∀ u, |u|≤headRadius → f u≤(headB q c)^2)
    (hPos : ∀ u, headRadius≤u → u≤U → f u=exp (-B u)*‖Fpos (B u)‖^2)
    (hNeg : ∀ u, headRadius≤u → u≤U → f (-u)=exp (-B u)*‖Fneg (B u)‖^2)
    (hTpos : (21/10)*tail U Fpos ≤ 15*U*(D q U 0)^2)
    (hTneg : (21/10)*tail U Fneg ≤ 15*U*(D q U 0)^2) :
    (∫ u in -U..U, f u)/(2*Real.pi) ≤ 17*U*(D q U 0)^2 := by
  have hU0 : 0≤U := by linarith
  have hRad : headRadius≤U := by
    rw [←radius_eq,←invB_B hU0]
    apply Real.sqrt_le_sqrt (sub_le_sub_right (Real.exp_le_exp.mpr _) 1)
    linarith [(endpoint hU).1]
  have hRad0 : 0≤headRadius := headRadius_nonneg
  have hsub (a b : ℝ) (ha : -U≤a) (hab : a≤b) (hb : b≤U) :
      IntervalIntegrable f volume a b := by
    apply hI.mono_set
    rw [Set.uIcc_of_le hab,Set.uIcc_of_le (by linarith : -U≤U)]
    exact Icc_subset_Icc ha hb
  have hIleft := hsub (-U) (-headRadius) le_rfl (by linarith) (by linarith)
  have hIhd := hsub (-headRadius) headRadius (by linarith) (by linarith) hRad
  have hIr := hsub headRadius U (by linarith) hRad le_rfl
  have hAdd :
      (∫ u in -U..U, f u) = (∫ u in -U..-headRadius, f u) +
        (∫ u in -headRadius..headRadius, f u) + (∫ u in headRadius..U, f u) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hIleft hIhd,
      intervalIntegral.integral_add_adjacent_intervals (hIleft.trans hIhd) hIr]
  have hP : (∫ u in headRadius..U, f u)/(2*Real.pi) = tail U Fpos := by
    unfold tail
    rw [radius_eq]
    congr 1
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le hRad] at hu
    exact hPos u hu.1 hu.2
  have hN : (∫ u in -U..-headRadius, f u)/(2*Real.pi) = tail U Fneg := by
    rw [←intervalIntegral.integral_comp_neg f (a:=headRadius) (b:=U)]
    unfold tail
    rw [radius_eq]
    congr 1
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le hRad] at hu
    exact hNeg u hu.1 hu.2
  rw [hAdd,add_div,add_div,hP,hN]
  have hH := (normalized_head_energy f (headB q c) hIhd hHead).trans (head_scalar hU hc hc')
  have hD : 0≤U*(D q U 0)^2 := by positivity
  nlinarith only [hH,hTpos,hTneg,hD]

#print axioms symmetric_budget
end GBLinnikE2FullZeroBudget
