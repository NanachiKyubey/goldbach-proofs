import GBLinnikSmallHShape
import GBLinnikSmallMomentsBase

open MeasureTheory Real Set
noncomputable section
namespace GBLinnikSmallHIntegrals
open GBLinnikSmallHShape GBLinnikSmallMomentsBase

lemma early_rpow {t : ℝ} (ht : 0<t) : early t ≤ c0*t^(-(1/2):ℝ) := by
  have h := early_le ht
  rw [Real.rpow_neg ht.le,←Real.sqrt_eq_rpow,←div_eq_mul_inv]
  exact h

lemma P_late {d t : ℝ} (ht : t∈Ioi (split d)) : P d t = late d t :=
  ite_eq_right ht.not_ge

lemma P_early {d t : ℝ} (ht : t∈Ioc 0 (split d)) : P d t = early t := ite_eq_left ht.2

lemma P_low {d : ℝ} (hd : 0<d) :
    (∫ t in Ioc 0 (split d), P d t) ≤ 2*c0*√(split d) := by
  have hA := (early_cont.integrableOn_Icc (μ:=volume) (a:=0) (b:=split d)).mono_set Ioc_subset_Icc_self
  have hB : IntegrableOn (fun t : ℝ => c0*t^(-(1/2):ℝ)) (Ioc 0 (split d)) := by
    have hh : IntervalIntegrable (fun t : ℝ => t^(-(1/2):ℝ)) volume 0 (split d) :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    exact hh.1.const_mul _
  rw [setIntegral_congr_fun measurableSet_Ioc (fun t ht => P_early ht)]
  calc
    _ ≤ ∫ t in Ioc 0 (split d), c0*t^(-(1/2):ℝ) :=
      setIntegral_mono_on hA hB measurableSet_Ioc (fun t ht => early_rpow ht.1)
    _ = _ := by rw [integral_const_mul,rpow_half_interval (split_pos hd)]; ring

lemma P_low_moment {d : ℝ} (hd : 0<d) :
    (∫ t in Ioc 0 (split d), t*P d t) ≤ (2/3)*c0*split d*√(split d) := by
  have hA := ((continuous_id.mul early_cont).integrableOn_Icc (μ:=volume)
    (a:=0) (b:=split d)).mono_set Ioc_subset_Icc_self
  have hB : IntegrableOn (fun t : ℝ => c0*(t*t^(-(1/2):ℝ))) (Ioc 0 (split d)) := by
    have hE : IntervalIntegrable (fun t : ℝ => t^(1/2:ℝ)) volume 0 (split d) :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hi : IntegrableOn (fun t : ℝ => c0*t^(1/2:ℝ)) (Ioc 0 (split d)) := hE.1.const_mul c0
    refine IntegrableOn.congr_fun hi ?_ measurableSet_Ioc
    intro t ht
    change c0*t^(1/2:ℝ)=c0*(t*t^(-(1/2):ℝ))
    congr 1
    nth_rewrite 2 [← Real.rpow_one t]
    rw [← Real.rpow_add ht.1]
    norm_num
  rw [setIntegral_congr_fun measurableSet_Ioc (fun t ht => by rw [P_early ht])]
  calc
    _ ≤ ∫ t in Ioc 0 (split d), c0*(t*t^(-(1/2):ℝ)) := by
      apply setIntegral_mono_on hA hB measurableSet_Ioc
      intro t ht
      have h := mul_le_mul_of_nonneg_left (early_rpow ht.1) ht.1.le
      change t * early t≤_
      simpa only [mul_left_comm t c0] using h
    _ = _ := by rw [integral_const_mul,rpow_half_moment (split_pos hd)]; ring

lemma integ_exp {d : ℝ} (hd : 0<d) (b : ℝ) :
    IntegrableOn (fun t : ℝ => Real.exp (-(d*t))) (Ioi b) := by
  simpa only [neg_mul] using integrableOn_exp_mul_Ioi (a:=-d) (neg_neg_of_pos hd) b

lemma integ_texp {d b : ℝ} (hd : 0<d) (hb : 0≤b) :
    IntegrableOn (fun t : ℝ => t*Real.exp (-(d*t))) (Ioi b) := by
  have h0 : IntegrableOn (fun t : ℝ => t*Real.exp (-(d*t))) (Ioi 0) := by
    simpa only [Real.rpow_one,neg_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (s:=(1:ℝ)) (p:=(1:ℝ)) (b:=d)
        (by norm_num) (by norm_num) hd
  exact h0.mono_set (fun t ht => hb.trans_lt ht)

lemma P_ints {d : ℝ} (hd : 0<d) (hd' : d≤Real.pi/2) :
    IntegrableOn (P d) (Ioi 0) ∧ IntegrableOn (fun t => t*P d t) (Ioi 0) := by
  have hp := P_cont hd hd'
  have hlow := (hp.integrableOn_Icc (μ:=volume) (a:=0) (b:=split d)).mono_set Ioc_subset_Icc_self
  have hlow' := ((continuous_id.mul hp).integrableOn_Icc (μ:=volume) (a:=0) (b:=split d)).mono_set Ioc_subset_Icc_self
  have hhi0 : IntegrableOn (late d) (Ioi (split d)) := (integ_exp hd _).const_mul _
  have hhi : IntegrableOn (P d) (Ioi (split d)) :=
    IntegrableOn.congr_fun hhi0 (fun t ht => (P_late ht).symm) measurableSet_Ioi
  have hhi' : IntegrableOn (fun t => t*P d t) (Ioi (split d)) := by
    have hh : IntegrableOn (fun t => √d*(t*Real.exp (-(d*t)))) (Ioi (split d)) :=
      (integ_texp hd (split_pos hd).le).const_mul _
    refine IntegrableOn.congr_fun hh ?_ measurableSet_Ioi
    intro t ht
    change √d*(t*Real.exp (-(d*t))) = t*P d t
    rw [P_late ht]
    unfold late
    ring
  rw [←Ioc_union_Ioi_eq_Ioi (split_pos hd).le]
  exact ⟨integrableOn_union.mpr ⟨hlow,hhi⟩,integrableOn_union.mpr ⟨hlow',hhi'⟩⟩

lemma exponent_split {d : ℝ} (hd : 0<d) :
    Real.exp (-(d*split d)) = Real.exp (-(1/2:ℝ)) := by
  congr 1
  unfold split
  field_simp [hd.ne']

lemma early_relation {d : ℝ} (hd : 0<d) :
    (2*c0*√(split d))*√d = Real.exp (-(1/2:ℝ)) := by
  apply (sq_eq_sq₀ (by positivity [c0_pos.le]) (Real.exp_pos _).le).mp
  unfold c0
  rw [mul_pow,mul_pow,mul_pow,inv_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (split_pos hd).le,
    Real.sq_sqrt hd.le,exp_sq_neg_half]
  unfold split
  field_simp [hd.ne',(Real.exp_pos 1).ne']

lemma raw_bound0 {d : ℝ} (hd : 0<d) (hd' : d≤Real.pi/2) :
    (∫ t in Ioi 0, P d t) ≤ 2*Real.exp (-(1/2:ℝ))/√d := by
  have hdS : 0<√d := Real.sqrt_pos.2 hd
  have hg : (∫ t in Ioi (split d), P d t) = √d*Real.exp (-(1/2:ℝ))/d := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => P_late ht)]
    unfold late
    rw [integral_const_mul, exp_tail_moment0 hd, exponent_split hd]
    ring
  have hp := P_cont hd hd'
  have hL := (hp.integrableOn_Icc (μ:=volume) (a:=0) (b:=split d)).mono_set Ioc_subset_Icc_self
  have hR : IntegrableOn (P d) (Ioi (split d)) :=
    (P_ints hd hd').1.mono_set (fun t ht => (split_pos hd).trans ht)
  rw [←Ioc_union_Ioi_eq_Ioi (split_pos hd).le,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hL hR, hg]
  calc
    _ ≤ 2*c0*√(split d)+√d*Real.exp (-(1/2:ℝ))/d :=
      add_le_add_left (P_low hd) _
    _ = _ := by
      have h1 := (eq_div_iff hdS.ne').2 (early_relation hd)
      rw [h1]
      have hs := Real.sq_sqrt hd.le
      generalize hS : √d = a at hs hdS ⊢
      rw [←hs]
      field_simp [hdS.ne']
      ring

lemma raw_bound1 {d : ℝ} (hd : 0<d) (hd' : d≤Real.pi/2) :
    (∫ t in Ioi 0, t*P d t) ≤ (5/3)*Real.exp (-(1/2:ℝ))/(d*√d) := by
  have hdS : 0<√d := Real.sqrt_pos.2 hd
  have hg : (∫ t in Ioi (split d), t*P d t) =
      √d*(split d/d+1/d^2)*Real.exp (-(1/2:ℝ)) := by
    have ht (t : ℝ) (h : t∈Ioi (split d)) : t*P d t = √d*(t*Real.exp (-(d*t))) := by
      rw [P_late h]
      unfold late
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi ht,integral_const_mul,exp_tail_moment1 hd,exponent_split hd]
    ring
  have hp := P_cont hd hd'
  have hL : IntegrableOn (fun t => t*P d t) (Ioc 0 (split d)) :=
    ((continuous_id.mul hp).integrableOn_Icc (μ:=volume) (a:=0) (b:=split d)).mono_set Ioc_subset_Icc_self
  have hR : IntegrableOn (fun t => t*P d t) (Ioi (split d)) :=
    (P_ints hd hd').2.mono_set (fun t ht => (split_pos hd).trans ht)
  rw [←Ioc_union_Ioi_eq_Ioi (split_pos hd).le,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hL hR, hg]
  calc
    _ ≤ (2/3)*c0*split d*√(split d)+√d*(split d/d+1/d^2)*Real.exp (-(1/2:ℝ)) :=
      add_le_add_left (P_low_moment hd) _
    _ = _ := by
      have h1 := (eq_div_iff hdS.ne').2 (early_relation hd)
      have h2 : (2/3)*c0*split d*√(split d) =
          (split d)/3*(2*c0*√(split d)) := by ring
      rw [h2,h1]
      unfold split
      have hs := Real.sq_sqrt hd.le
      generalize hS : √d = a at hs hdS ⊢
      rw [←hs]
      field_simp [hdS.ne']
      ring

#print axioms raw_bound0
#print axioms raw_bound1
end GBLinnikSmallHIntegrals
