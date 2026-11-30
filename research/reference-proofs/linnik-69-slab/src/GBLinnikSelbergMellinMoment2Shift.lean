import GBLinnikSelbergQuarterKernel

open Set MeasureTheory Complex
noncomputable section
namespace GBLinnikSelbergMellinMoment2Shift
open GBLinnikSelbergMellinIBP

lemma centered (δ u : ℝ) : f2 δ u =
    ((2*Real.pi^2*(Real.cos (Real.pi*δ)*Real.cos (2*Real.pi*(u+δ/2)) -
      Real.cos (4*Real.pi*(u+δ/2))):ℝ):ℂ) := by
  let a := 2*Real.pi*u
  let b := 2*Real.pi*(u+δ)
  have k1 : 2*(Real.pi*u)=a := by unfold a; ring
  have k2 : 2*(Real.pi*(u+δ))=b := by unfold b; ring
  have k3 : (a+b)/2=2*Real.pi*(u+δ/2) := by unfold a b; ring
  have k4 : (b-a)/2=Real.pi*δ := by unfold a b; ring
  have k5 : a+b=4*Real.pi*(u+δ/2) := by unfold a b; ring
  have hab : (Real.cos a+Real.cos b)/2 =
      Real.cos ((a+b)/2)*Real.cos ((b-a)/2) := by
    have h := Real.cos_add_cos a b
    rw [show (a-b)/2=-((b-a)/2) by ring,Real.cos_neg] at h
    linarith
  unfold f2
  rw [Real.sin_sq_eq_half_sub,Real.sin_sq_eq_half_sub,k1,k2,← k3,← k4,← k5,
    mul_comm (Real.cos ((b-a)/2)) (Real.cos ((a+b)/2)),← hab, Real.cos_add]
  congr 1
  change 2*Real.pi^2*(Real.cos a*(1/2-Real.cos b/2)+Real.sin a*Real.sin b+
    Real.cos b*(1/2-Real.cos a/2)) =
    2*Real.pi^2*((Real.cos a+Real.cos b)/2-(Real.cos a*Real.cos b-Real.sin a*Real.sin b))
  ring

lemma centered_difference (δ v : ℝ) :
    ‖f2 δ (v-δ/2)‖ ≤ ‖f2 0 v‖ + Real.pi^4*δ^2 := by
  have h₀ : 0≤1-Real.cos (Real.pi*δ) := sub_nonneg.mpr (Real.cos_le_one _)
  have ha : (2:ℝ)*Real.pi^2*(1-Real.cos (Real.pi*δ)) ≤ Real.pi^4*δ^2 := by
    have hsin : Real.sin (Real.pi*δ/2)^2 ≤ (Real.pi*δ/2)^2 := Real.sin_sq_le_sq
    have h1 : 1-Real.cos (Real.pi*δ)=2*Real.sin (Real.pi*δ/2)^2 := by
      conv_lhs => rw [show Real.pi*δ=2*(Real.pi*δ/2) by ring, Real.cos_two_mul]
      nlinarith [Real.sin_sq_add_cos_sq (Real.pi*δ/2)]
    rw [h1]
    have h := mul_le_mul_of_nonneg_left hsin (show 0≤4*Real.pi^2 by positivity)
    nlinarith only [h]
  have he : f2 δ (v-δ/2) = f2 0 v +
      ((2*Real.pi^2*((Real.cos (Real.pi*δ)-1)*Real.cos (2*Real.pi*v)):ℝ):ℂ) := by
    rw [centered,centered,show v-δ/2+δ/2=v by ring]
    simp only [zero_div,add_zero,mul_zero,Real.cos_zero,one_mul,← ofReal_add]
    congr 1
    ring
  rw [he]
  apply (norm_add_le _ _).trans
  apply add_le_add_right _ _
  rw [norm_real,Real.norm_eq_abs,abs_mul (2*Real.pi^2), abs_mul (Real.cos (Real.pi*δ)-1),
    abs_of_nonneg (show 0≤2*Real.pi^2 by positivity),
    abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one _)),neg_sub]
  exact ((mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right h₀ (Real.abs_cos_le_one _)) (show 0≤2*Real.pi^2 by positivity))).trans ha

private lemma power_scale {a : ℝ} (ha : 0≤a) (ha' : a≤101/1600) :
    (1-a)^(3/2:ℝ) ≤ 1-(36/25)*a := by
  have h : Real.sqrt (1-a) ≤ 1-a/2 := by
    apply (Real.sqrt_le_iff.mpr ⟨by linarith,?_⟩)
    nlinarith [sq_nonneg a]
  have hh := mul_le_mul_of_nonneg_left h (by linarith : 0≤1-a)
  have hpow : (1-a)^(3/2:ℝ) = (1-a)*Real.sqrt (1-a) := by
    rw [show (3/2:ℝ)=1+1/2 by norm_num, Real.rpow_add (by linarith : 0<1-a),
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [hpow]
  apply hh.trans
  have ha'' : a^2≤(3/25)*a := by
    have h := mul_le_mul_of_nonneg_right ha' ha
    nlinarith only [h,ha]
  nlinarith

theorem uniform_of_fixed (hM : moment 0 (f2 0) (3/2)≤63/10) {δ : ℝ}
    (hδ₀ : 0≤δ) (hδ₁ : δ≤101/800) :
    moment δ (f2 δ) (3/2) ≤ 32/5 := by
  let a := δ/2
  let τ := (1-a)^(3/2:ℝ)
  let c := Real.pi^4*δ^2
  let F (v : ℝ) := ‖f2 δ (v-a)‖ * (v-a)^(3/2:ℝ)
  let G (v : ℝ) := τ*(‖f2 0 v‖*v^(3/2:ℝ)) + c*v^(3/2:ℝ)
  have ha : 0≤a := by unfold a; linarith
  have ha' : a≤101/1600 := by unfold a; linarith
  have ha1 : a≤1-a := by linarith
  have hτ : 0≤τ := by unfold τ; exact Real.rpow_nonneg (by linarith) _
  have hτ1 : τ≤1 := by unfold τ; exact Real.rpow_le_one (by linarith) (by linarith) (by norm_num)
  have hc : 0≤c := by unfold c; positivity
  have hF : Continuous F := by
    unfold F
    apply Continuous.mul
    · unfold f2; fun_prop
    · apply (Real.continuous_rpow_const (by norm_num : (0:ℝ)≤3/2)).comp
      fun_prop
  have hG : Continuous G := by
    have hpow : Continuous (fun v : ℝ => v^(3/2:ℝ)) := Real.continuous_rpow_const
    have hf2 : Continuous (f2 0) := by unfold f2; fun_prop
    unfold G
    exact (continuous_const.mul (hf2.norm.mul hpow)).add (continuous_const.mul hpow)
  have hshift : moment δ (f2 δ) (3/2) = ∫ v in a..(1-a), F v := by
    have h := intervalIntegral.integral_comp_add_right F (a:=0) (b:=1-δ) a
    rw [zero_add,show 1-δ+a=1-a by unfold a; ring] at h
    rw [← h]
    unfold moment
    apply intervalIntegral.integral_congr
    intro u hu
    dsimp [F]
    rw [add_sub_cancel_right]
  have hpt (v : ℝ) (hv : v∈Icc a (1-a)) : F v≤G v := by
    have hv0 : 0≤v := ha.trans hv.1
    have hv1 : v≤1 := hv.2.trans (by linarith)
    have hsub : 0≤v-a := sub_nonneg.mpr hv.1
    have hineq : v-a≤(1-a)*v := by nlinarith [mul_nonneg ha (sub_nonneg.mpr hv1)]
    have hpow := Real.rpow_le_rpow hsub (hineq) (show (0:ℝ)≤3/2 by norm_num)
    rw [Real.mul_rpow (by linarith : 0≤1-a) hv0] at hpow
    have hpv : 0≤v^(3/2:ℝ) := Real.rpow_nonneg hv0 _
    have hpw : (v-a)^(3/2:ℝ)≤v^(3/2:ℝ) :=
      Real.rpow_le_rpow hsub (by linarith) (by norm_num)
    dsimp [F,G]
    calc
      _ ≤ (‖f2 0 v‖+c)*(v-a)^(3/2:ℝ) :=
        mul_le_mul_of_nonneg_right (centered_difference δ v) (Real.rpow_nonneg hsub _)
      _ = ‖f2 0 v‖*(v-a)^(3/2:ℝ)+c*(v-a)^(3/2:ℝ) := by ring
      _ ≤ ‖f2 0 v‖*(τ*v^(3/2:ℝ))+c*v^(3/2:ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left hpow (norm_nonneg _)) (mul_le_mul_of_nonneg_left hpw hc)
      _ = _ := by ring
  have hGpos (v : ℝ) (hv : v ∈ Ioc (0:ℝ) 1) : 0≤G v := by
    unfold G
    exact add_nonneg (mul_nonneg hτ (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hv.1.le _)))
      (mul_nonneg hc (Real.rpow_nonneg hv.1.le _))
  have hmain : moment δ (f2 δ) (3/2) ≤ τ * moment 0 (f2 0) (3/2) + (2/5)*c := by
    rw [hshift]
    calc
      _ ≤ ∫ v in a..(1-a), G v :=
        intervalIntegral.integral_mono_on ha1 (hF.intervalIntegrable _ _) (hG.intervalIntegrable _ _) hpt
      _ ≤ ∫ v in (0:ℝ)..1, G v :=
        intervalIntegral.integral_mono_interval ha ha1 (by linarith)
          ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall hGpos)) (hG.intervalIntegrable _ _)
      _ = _ := by
        have hp : IntervalIntegrable (fun v : ℝ => v^(3/2:ℝ)) volume 0 1 :=
          (Real.continuous_rpow_const (by norm_num : (0:ℝ)≤3/2)).intervalIntegrable _ _
        have hF0 : Continuous (f2 0) := by unfold f2; fun_prop
        unfold G moment
        rw [intervalIntegral.integral_add ((hp.continuousOn_mul hF0.norm.continuousOn).const_mul τ)
          (hp.const_mul c), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          integral_rpow (Or.inl (by norm_num : (-1:ℝ)<3/2))]
        norm_num
        ring
  have hτ' : τ≤1-(18/25)*δ := by unfold τ; have h := power_scale ha ha'; unfold a at h; linarith
  have hπ := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 4
  have hδ2 : δ^2 ≤ (101/800)*δ := by nlinarith only [mul_le_mul_of_nonneg_right hδ₁ hδ₀]
  have hC : (2/5:ℝ)*c ≤ (2/5)*(3.15:ℝ)^4*(101/800)*δ := by
    unfold c
    calc
      (2/5:ℝ)*(Real.pi^4*δ^2) ≤ (2/5)*((3.15:ℝ)^4*δ^2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hπ (sq_nonneg _)) (by norm_num)
      _ = ((2/5)*(3.15:ℝ)^4)*δ^2 := by ring
      _ ≤ ((2/5)*(3.15:ℝ)^4)*((101/800)*δ) := mul_le_mul_of_nonneg_left hδ2 (by positivity)
      _ = _ := by ring
  have hMnon : 0≤moment 0 (f2 0) (3/2) := by
    unfold moment
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro v hv
    exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hv.1 _)
  have hM' : τ * moment 0 (f2 0) (3/2) ≤ (1-(18/25)*δ)*(63/10) :=
    mul_le_mul hτ' hM hMnon (hτ.trans hτ')
  exact hmain.trans (by nlinarith only [hM',hC,hδ₁])

end GBLinnikSelbergMellinMoment2Shift

#print axioms GBLinnikSelbergMellinMoment2Shift.uniform_of_fixed
