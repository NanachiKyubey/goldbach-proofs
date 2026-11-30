import GBLinnikSelbergFixedMoment2Cos
import GBLinnikSelbergMellinMoment2Shift

open Real Set MeasureTheory
noncomputable section
namespace GBLinnikSelbergFixedMoment2
open GBLinnikSelbergFixedMoment2Cos
open GBLinnikSelbergMellinIBP

def R (c : ℚ) : ℚ := series 2 c-series 4 c

def S (c : ℝ) : ℝ := C 2 c-C 4 c

set_option maxHeartbeats 0 in
private theorem cert :
    0≤R (1/3) ∧ (1/3:ℚ)^2*(5774/10000)*R (1/3)+2/10^6≤187/10000 ∧
    R (2/3)≤0 ∧ -(1288/10000:ℚ)≤(2/3:ℚ)^2*(8165/10000)*R (2/3)-2/10^6 ∧
    R 1+2/10^6≤209/10000 := by decide +kernel

lemma signed_approx {c : ℚ} (hc : 0<c) (hc1 : c≤1) :
    |S (c:ℝ) - (c:ℝ)^(5/2:ℝ)*(R c:ℝ)|≤2/10^6 := by
  have e₂ := integral_error (u:=2) (by norm_num) hc hc1
  have e₄ := integral_error (u:=4) (by norm_num) hc hc1
  unfold S R
  rw [Rat.cast_sub]
  have he : C 2 (c:ℝ)-C 4 (c:ℝ) - (c:ℝ)^(5/2:ℝ)*((series 2 c:ℝ)-(series 4 c:ℝ)) =
      (C 2 (c:ℝ)-(c:ℝ)^(5/2:ℝ)*(series 2 c:ℝ))-(C 4 (c:ℝ)-(c:ℝ)^(5/2:ℝ)*(series 4 c:ℝ)) := by ring
  rw [he]
  exact (abs_sub _ _).trans (by linarith)

lemma power_sqrt {c : ℝ} (hc : 0<c) : c^(5/2:ℝ)=c^2*Real.sqrt c := by
  rw [show (5/2:ℝ)=2+1/2 by norm_num,Real.rpow_add hc,Real.rpow_two, ← Real.sqrt_eq_rpow]

private lemma small :
    S (1/3)≤187/10000 := by
  have h := abs_le.mp (signed_approx (c:=1/3) (by norm_num) (by norm_num))
  have hs : Real.sqrt (1/3:ℝ) ≤ 5774/10000 := by
    exact Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hR : 0≤(R (1/3):ℝ) := by exact_mod_cast cert.1
  have hC : (1/3:ℝ)^2*(5774/10000)*(R (1/3):ℝ)+2/10^6≤187/10000 := by
    have hq := (Rat.cast_le (K:=ℝ)).mpr cert.2.1
    push_cast at hq
    exact hq
  norm_num only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at h
  rw [power_sqrt (by norm_num : (0:ℝ)<1/3)] at h
  have hbound := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs (show 0≤(1/3:ℝ)^2 by positivity)) hR
  linarith only [h.2,hC,hbound]

private lemma medium :
    -(1288/10000:ℝ)≤ S (2/3) := by
  have h := abs_le.mp (signed_approx (c:=2/3) (by norm_num) (by norm_num))
  have hs : Real.sqrt (2/3:ℝ) ≤ 8165/10000 := by
    exact Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hR : (R (2/3):ℝ)≤0 := by exact_mod_cast cert.2.2.1
  have hC : -(1288/10000:ℝ)≤(2/3:ℝ)^2*(8165/10000)*(R (2/3):ℝ)-2/10^6 := by
    have hq := (Rat.cast_le (K:=ℝ)).mpr cert.2.2.2.1
    push_cast at hq
    exact hq
  norm_num only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at h
  rw [power_sqrt (by norm_num : (0:ℝ)<2/3)] at h
  have hbound := mul_le_mul_of_nonpos_right
    (mul_le_mul_of_nonneg_left hs (show 0≤(2/3:ℝ)^2 by positivity)) hR
  linarith only [h.1,hC,hbound]

private lemma one :
    S 1≤209/10000 := by
  have h := (abs_le.mp (signed_approx (c:=1) (by norm_num) (by norm_num))).2
  have hC : (R 1:ℝ)+2/10^6≤209/10000 := by
    have hq := (Rat.cast_le (K:=ℝ)).mpr cert.2.2.2.2
    push_cast at hq
    exact hq
  norm_num at h
  linarith only [h,hC]

private def W (x : ℝ) : ℝ := (Real.cos (2*π*x)-Real.cos (4*π*x))*x^(3/2:ℝ)

private lemma W_cont : Continuous W := by
  have h₂ : Continuous (fun x : ℝ => Real.cos (2*π*x)) := by fun_prop
  have h₄ : Continuous (fun x : ℝ => Real.cos (4*π*x)) := by fun_prop
  exact (h₂.sub h₄).mul Real.continuous_rpow_const

private lemma integral_eq_S (b : ℝ) : (∫ x in (0:ℝ)..b, W x)=S b := by
  have hp : Continuous (fun x : ℝ => x^(3/2:ℝ)) := Real.continuous_rpow_const
  unfold W S C
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub]
  · rfl
  · exact ((show Continuous (fun x : ℝ => Real.cos (2*π*x)) by fun_prop).mul hp).intervalIntegrable _ _
  · exact ((show Continuous (fun x : ℝ => Real.cos (4*π*x)) by fun_prop).mul hp).intervalIntegrable _ _

private lemma sin_form (x : ℝ) : W x = (2*Real.sin (3*π*x)*Real.sin (π*x))*x^(3/2:ℝ) := by
  unfold W
  rw [show 2*π*x=3*π*x-π*x by ring,show 4*π*x=3*π*x+π*x by ring,Real.cos_sub,Real.cos_add]
  ring

private lemma sine_positive {x : ℝ} (h₀ : 0≤x) (h₁ : x≤1) :
    0≤Real.sin (π*x) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (by nlinarith only [mul_le_mul_of_nonneg_left h₁ Real.pi_pos.le])

private lemma W_sign₀ (x : ℝ) (hx : x∈Icc (0:ℝ) (1/3)) : 0≤W x := by
  rw [sin_form,show 3*π*x=π*(3*x) by ring]
  have h₀ : 0≤x := hx.1
  have h₁ : x≤1 := by linarith [hx.2]
  have hs : 0≤Real.sin (π*(3*x)) := sine_positive (by linarith [hx.1]) (by linarith [hx.2])
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hs) (sine_positive h₀ h₁))
    (Real.rpow_nonneg h₀ _)

private lemma W_sign₁ (x : ℝ) (hx : x∈Icc (1/3:ℝ) (2/3)) : W x≤0 := by
  rw [sin_form,show 3*π*x=π*(3*x-1)+π by ring,Real.sin_add_pi]
  have hx0 : 0≤x := by linarith [hx.1]
  have h := sine_positive (show 0≤3*x-1 by linarith [hx.1]) (show 3*x-1≤1 by linarith [hx.2])
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (neg_nonpos.mpr h))
      (sine_positive hx0 (by linarith [hx.2]))) (Real.rpow_nonneg hx0 _)

private lemma W_sign₂ (x : ℝ) (hx : x∈Icc (2/3:ℝ) 1) : 0≤W x := by
  rw [sin_form,show 3*π*x=π*(3*x-2)+2*π by ring,Real.sin_add_two_pi]
  have hx0 : 0≤x := by linarith [hx.1]
  exact mul_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) (sine_positive (by linarith [hx.1]) (by linarith [hx.2])))
      (sine_positive hx0 hx.2)) (Real.rpow_nonneg hx0 _)

private lemma abs_W_integral :
    (∫ x in (0:ℝ)..1, |W x|) = S 1-2*S (2/3)+2*S (1/3) := by
  have hAbs : Continuous (fun x => |W x|) := W_cont.abs
  have hs₀ : (∫ x in (0:ℝ)..(1/3), |W x|)= S (1/3) := by
    rw [← integral_eq_S]
    exact intervalIntegral.integral_congr (fun x hx => abs_of_nonneg (W_sign₀ x (by rwa [uIcc_of_le (by norm_num)] at hx)))
  have hs₁ : (∫ x in (1/3:ℝ)..(2/3), |W x|)= -(∫ x in (1/3:ℝ)..(2/3), W x) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr (fun x hx => abs_of_nonpos (W_sign₁ x (by rwa [uIcc_of_le (by norm_num)] at hx)))
  have hs₂ : (∫ x in (2/3:ℝ)..1, |W x|)= (∫ x in (2/3:ℝ)..1, W x) := by
    exact intervalIntegral.integral_congr (fun x hx => abs_of_nonneg (W_sign₂ x (by rwa [uIcc_of_le (by norm_num)] at hx)))
  have h₁ := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (W_cont.intervalIntegrable (0:ℝ) (1/3)) (W_cont.intervalIntegrable (1/3) (2/3))
  have h₂ := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (W_cont.intervalIntegrable (0:ℝ) (2/3)) (W_cont.intervalIntegrable (2/3) 1)
  simp only [integral_eq_S] at h₁ h₂
  rw [← intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (hAbs.intervalIntegrable (0:ℝ) (2/3)) (hAbs.intervalIntegrable (2/3) 1)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (hAbs.intervalIntegrable (0:ℝ) (1/3)) (hAbs.intervalIntegrable (1/3) (2/3))]
  rw [hs₀,hs₁,hs₂]
  linarith only [h₁,h₂]

theorem fixed_cap : moment 0 (f2 0) (3/2) ≤ 63/10 := by
  have he : moment 0 (f2 0) (3/2) = 2*π^2*(∫ x in (0:ℝ)..1, |W x|) := by
    unfold moment
    rw [sub_zero, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro x hx
    dsimp only
    rw [GBLinnikSelbergMellinMoment2Shift.centered,zero_div,add_zero,mul_zero,Real.cos_zero,one_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_mul (2*π^2),abs_of_nonneg (show 0≤2*π^2 by positivity)]
    unfold W
    rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg hx.1.le _)]
    ring
  rw [he,abs_W_integral]
  have h : S 1-2*S (2/3)+2*S (1/3)≤3159/10000 := by linarith only [small,medium,one]
  have hp := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 2
  calc
    _ ≤ 2*π^2*(3159/10000) := mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ 2*(3.15:ℝ)^2*(3159/10000) := by nlinarith only [hp]
    _ ≤ _ := by norm_num

end GBLinnikSelbergFixedMoment2
#print axioms GBLinnikSelbergFixedMoment2.fixed_cap
