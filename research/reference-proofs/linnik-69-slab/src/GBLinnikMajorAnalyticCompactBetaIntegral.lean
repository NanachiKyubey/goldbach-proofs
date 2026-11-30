import GBLinnikMajorAnalyticCompactBetaBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory Set
namespace GBLinnikMajorAnalyticCompactBetaIntegral
open GBLinnikMajorAnalyticCompactBetaBounds
open GBLinnikMajorAnalyticCompactRiemann (discreteMain)
open GBLinnikFourier
noncomputable section

theorem inv_six_integral {a b : ℝ} (ha : 0<a) (hab : a≤b) :
    (∫ x in a..b, 1/(x^6))≤1/(5*a^5) := by
  have hbc : 0∉Set.uIcc a b := by
    rw [Set.uIcc_of_le hab]
    exact fun h => ha.not_ge h.1
  have hi := integral_zpow (a:=a) (b:=b) (n:=-6) (Or.inr ⟨by norm_num,hbc⟩)
  norm_num [zpow_neg,one_div] at hi
  have hb : 0≤(b^5)⁻¹ := by positivity [ha.trans_le hab]
  simp_rw [one_div]
  rw [hi,mul_inv]
  nlinarith only [hb]

theorem half_near_integral {N : ℕ} (hN : 1000≤N) {D : ℝ} (hD : 1<D)
    (hδ : D/(N:ℝ)≤1/10) :
    (∫ β in D/(N:ℝ)..1/10, ‖discreteMain N β‖^2) ≤
      (N:ℝ)/(20*(49/50)^6*Real.pi^2*(1-1/D^2)^2*D^5) := by
  have hNp' : 0<N := by omega
  have hN0 : 0<(N:ℝ) := by exact_mod_cast hNp'
  have hD0 : 0<D := by linarith
  let a := D/(N:ℝ)
  let C := 1/(4*(49/50)^6*Real.pi^2*(N:ℝ)^4*(1-1/D^2)^2)
  have ha : 0<a := div_pos hD0 hN0
  have hC : 0≤C := by unfold C; positivity
  have hδ' : a≤1/10 := hδ
  have hI : IntervalIntegrable (fun β => ‖discreteMain N β‖^2) volume a (1/10) := by
    apply (Continuous.pow (Continuous.norm _) 2).intervalIntegrable
    unfold discreteMain
    apply continuous_finsetSum
    intro n _
    have hw : Continuous (wave ((n+1:ℕ):ℤ)) := by unfold wave; fun_prop
    exact continuous_const.mul hw
  have hG : IntervalIntegrable (fun β : ℝ => C*(1/β^6)) volume a (1/10) := by
    apply ContinuousOn.intervalIntegrable_of_Icc hδ'
    apply continuousOn_const.mul
    apply continuousOn_const.div ((continuous_pow 6).continuousOn)
    exact fun x hx => pow_ne_zero _ ((ha.trans_le hx.1).ne')
  have hP (β : ℝ) (hβ : β∈Icc a (1/10)) :
      ‖discreteMain N β‖^2 ≤ C*(1/β^6) := by
    have h := low_tail_bound hN hD hβ.1 hβ.2
    unfold C
    convert h using 1
    simp only [one_div,mul_inv]
  have hE := intervalIntegral.integral_mono_on hδ' hI hG hP
  rw [intervalIntegral.integral_const_mul] at hE
  apply (hE.trans (mul_le_mul_of_nonneg_left (inv_six_integral ha hδ') hC)).trans_eq
  unfold C a
  have hnDsq : (1-1/D^2)≠0 := by
    have hh : 1<D^2 := by
      simpa only [one_pow] using (pow_lt_pow_iff_left₀ (by norm_num : (0:ℝ)≤1) hD0.le (by decide : (2:ℕ)≠0)).mpr hD
    have : 1/D^2<1 := (div_lt_one (by positivity)).2 hh
    exact (sub_pos.mpr this).ne'
  field_simp [hN0.ne',hD0.ne',Real.pi_ne_zero,hnDsq]
  <;> ring

theorem half_far_integral {N : ℕ} (hN : 1000≤N) :
    (∫ β in (1/10:ℝ)..1/2, ‖discreteMain N β‖^2) ≤
      17_000_000/(N:ℝ)^4 := by
  have hi : IntervalIntegrable (fun β => ‖discreteMain N β‖^2) volume (1/10) (1/2) := by
    apply (Continuous.pow (Continuous.norm _) 2).intervalIntegrable
    unfold discreteMain
    apply continuous_finsetSum
    intro n _
    have hw : Continuous (wave ((n+1:ℕ):ℤ)) := by unfold wave; fun_prop
    exact continuous_const.mul hw
  have h := intervalIntegral.integral_mono_on (by norm_num : (1/10:ℝ)≤1/2) hi intervalIntegrable_const
    (fun x hx => far_tail_bound hN hx.1 hx.2)
  rw [intervalIntegral.integral_const,smul_eq_mul] at h
  exact h.trans (mul_le_of_le_one_left (by positivity) (by norm_num))

/-- The paper's normalized doubled positive tail, with 1.15 slack only
from the near sine lower bound and 10⁻³⁰ for the far zone. -/
theorem normalized_doubled_tail {N : ℕ} (hN : 10^20≤N) {D : ℝ} (hD : 1<D)
    (hδ : D/(N:ℝ)≤1/10) :
    2*(∫ β in D/(N:ℝ)..1/2, ‖discreteMain N β‖^2)/((3:ℝ)*N/8) ≤
      1.15*4/(15*Real.pi^2*(1-1/D^2)^2*D^5)+10^(-30:ℤ) := by
  have hn0 : 0<N := by omega
  have hNr : 0<(N:ℝ) := by exact_mod_cast hn0
  have hNr' : (10:ℝ)^20≤N := by exact_mod_cast hN
  have hn1 : 1000≤N := by omega
  have hf : Continuous (fun β => ‖discreteMain N β‖^2) := by
    apply Continuous.pow (Continuous.norm _) 2
    unfold discreteMain
    apply continuous_finsetSum
    intro n _
    have hw : Continuous (wave ((n+1:ℕ):ℤ)) := by unfold wave; fun_prop
    exact continuous_const.mul hw
  have hI1 : IntervalIntegrable (fun β => ‖discreteMain N β‖^2) volume (D/(N:ℝ)) (1/10) :=
    hf.intervalIntegrable _ _
  have hI2 : IntervalIntegrable (fun β => ‖discreteMain N β‖^2) volume (1/10) (1/2) :=
    hf.intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hI1 hI2]
  have hA := half_near_integral hn1 hD hδ
  have hB := half_far_integral hn1
  have hS := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add hA hB)
    (show (0:ℝ)≤2 by norm_num)) (show 0≤(3:ℝ)*N/8 by positivity)
  apply hS.trans
  rw [mul_add,add_div]
  apply add_le_add
  · have hD0 : 0<D := by linarith
    have hA0 : 0≤Real.pi^2*(1-1/D^2)^2*D^5 := by positivity
    have hAF : (((49/50:ℝ)^6)⁻¹) ≤1.15 := by norm_num
    have hEq :
      2*((N:ℝ)/(20*(49/50)^6*Real.pi^2*(1-1/D^2)^2*D^5))/((3:ℝ)*N/8) =
        (((49/50:ℝ)^6)⁻¹)*4/(15*Real.pi^2*(1-1/D^2)^2*D^5) := by
      have hnn : 1<D^2 := by nlinarith only [hD,mul_pos (show 0<D-1 by linarith) (show 0<D+1 by linarith)]
      have hnz : (1-1/D^2)≠0 := (sub_pos.mpr ((div_lt_one (by positivity)).2 hnn)).ne'
      field_simp [hNr.ne', hD0.ne', hnz, Real.pi_ne_zero]
      <;> ring
    rw [hEq]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hAF (by norm_num)) (by positivity)
  · rw [show 2*(17_000_000/(N:ℝ)^4)/((3:ℝ)*N/8) = (272_000_000:ℝ)/(3*(N:ℝ)^5) by field_simp;ring]
    have hPow : (10:ℝ)^100≤(N:ℝ)^5 := by
      have h := pow_le_pow_left₀ (show 0≤(10:ℝ)^20 by positivity) hNr' 5
      rwa [← pow_mul] at h
    apply (div_le_iff₀ (by positivity : 0<3*(N:ℝ)^5)).2
    norm_num
    nlinarith only [hPow]


end
end GBLinnikMajorAnalyticCompactBetaIntegral
#print axioms GBLinnikMajorAnalyticCompactBetaIntegral.half_near_integral
#print axioms GBLinnikMajorAnalyticCompactBetaIntegral.half_far_integral

#print axioms GBLinnikMajorAnalyticCompactBetaIntegral.normalized_doubled_tail
