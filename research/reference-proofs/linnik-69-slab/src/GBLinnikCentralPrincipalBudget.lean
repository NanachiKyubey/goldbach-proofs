import GBLinnikCentralPrincipalGamma
import GBLinnikCentralPrincipalTotient

open Real
namespace GBLinnikCentralPrincipalGamma
open XiZeros GBLinnikMajorAnalyticCompletedZeros GBLinnikMajorAnalyticHadamardInputs
open GBLinnikMajorAnalyticGammaLaplace (K)
open GBLinnikE2SignedGamma (Z)
open GBLinnikSmallPhysicalParameters

noncomputable section

lemma physical_threshold {N : ℕ} (hN : (2^13-2)*2^61+4*10^18<N) :
    (10:ℝ)^22 ≤ Yof N := by
  have hN' : (18888854245460153466880:ℕ) < N := by simpa using hN
  have hNr : (18888854245460153466880:ℝ) < N := by exact_mod_cast hN'
  unfold Yof
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<6/5)).2
  norm_num
  linarith

/-- Script section 1, without a Rosser–Schoenfeld bound.
The factor in parentheses is the normalized principal Gamma residue.
The two square roots of Y multiplying the normalizing log encode the
Y^{-1/4} factor remaining after its original √Y physical amplitude. -/
theorem normalized_principal_budget (hGRH : rightNonvanishing) {N q : ℕ} [NeZero q]
    (hN : (2^13-2)*2^61+4*10^18<N)
    (hq : (23/2500:ℝ)*√(Yof N) ≤ q)
    {lam w : ℝ} (hl : 0<lam) (hw : |w|≤Umax q (Yof N)) :
    (|(ArithmeticFunction.moebius q : ℝ)|/(q.totient:ℝ)) *
      (√(2*π)/2) *
      (√(2*lam/π) * ‖∑' z : NontrivialZero,
      (analyticOrderNatAt riemannZeta z.val:ℂ)*K (Z lam w) z.val‖) /
      (√(√(Yof N))*Real.log (Yof N)) ≤ (1/100000000:ℝ) := by
  have hY := physical_threshold hN
  have hY₀ : 0 < Yof N := by linarith
  have hL := lower_log hN
  have hs : (10:ℝ)^11 ≤ √(Yof N) := by
    apply (Real.le_sqrt (by positivity) hY₀.le).2
    norm_num at hY ⊢
    exact hY
  have hss : (10:ℝ)^5 ≤ √(√(Yof N)) := by
    apply (Real.le_sqrt (by positivity) (Real.sqrt_nonneg _)).2
    norm_num at hs ⊢
    linarith
  have hq' := (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ)≤23/2500)).trans hq
  have hφn := le_twice_totient_sq q
  have hφr : (q:ℝ) ≤ 2*(q.totient:ℝ)^2 := by exact_mod_cast hφn
  have hφ : (10000:ℝ) ≤ q.totient := by
    by_contra! hn
    have hn' := mul_lt_mul_of_pos_left hn (by norm_num : (0:ℝ)<10000)
    have hneg := mul_nonneg (show 0 ≤ (q.totient:ℝ) by positivity) (show 0≤10000-(q.totient:ℝ) by linarith)
    have hqR : (920000000:ℝ) ≤ (q:ℝ) := by
      calc
        _ = (23/2500:ℝ)*10^11 := by norm_num
        _ ≤ _ := hq'
    nlinarith only [hqR,hφr,hn',hneg]
  have hμ : |(ArithmeticFunction.moebius q:ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=q))
  have hf : |(ArithmeticFunction.moebius q:ℝ)|/(q.totient:ℝ) ≤ 1/10000 := by
    exact (div_le_div_of_nonneg_right hμ (by linarith)).trans
      (one_div_le_one_div_of_le (by norm_num) hφ)
  have hr := residue_300 hGRH hl (hw.trans (Umax_le_300 hY₀ hq))
  have hπ : √(2*π)/2 ≤ (1.3:ℝ) := by
    have hh : √(2*π) ≤ (2.6:ℝ) := (Real.sqrt_le_iff.mpr
      ⟨by norm_num, by linarith [Real.pi_lt_d6]⟩)
    linarith
  have hd : (5000000:ℝ) ≤ √(√(Yof N))*Real.log (Yof N) := by
    have hh := mul_le_mul hss hL (by norm_num : (0:ℝ)≤50) (Real.sqrt_nonneg _)
    norm_num at hh
    exact hh
  apply (div_le_iff₀ (by linarith)).2
  have hnum := mul_le_mul (mul_le_mul hf hπ (by positivity) (by norm_num : (0:ℝ)≤1/10000))
    hr (by positivity) (by norm_num : (0:ℝ)≤1/10000*1.3)
  linarith only [hnum, hd]

/-- Direct physical scale at λ=1/Y, with no normalization inside the residue. -/
theorem principal_budget_physical (hGRH : rightNonvanishing) {N q : ℕ} [NeZero q]
    (hN : (2^13-2)*2^61+4*10^18<N)
    (hq : (23/2500:ℝ)*√(Yof N) ≤ q)
    {w : ℝ} (hw : |w| ≤ Umax q (Yof N)) :
    (|(ArithmeticFunction.moebius q:ℝ)|/(q.totient:ℝ)) *
      ‖∑' z : NontrivialZero, (analyticOrderNatAt riemannZeta z.val:ℂ) *
        K (Z (Yof N)⁻¹ w) z.val‖ ≤
      (1/100000000:ℝ) * ((Yof N)^(3/4:ℝ)*Real.log (Yof N)) := by
  let Y := Yof N
  have hY : 0 < Y := (by norm_num : 0<(10:ℝ)^22).trans_le (physical_threshold hN)
  have hS := Real.sqrt_pos.2 hY
  have hss := Real.sqrt_pos.2 hS
  have hL : 0 < Real.log Y := lt_of_lt_of_le (by norm_num) (lower_log hN)
  have hf : (√(2*π)/2) * √(2*Y⁻¹/π) = (√Y)⁻¹ := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, div_pow, Real.sq_sqrt (by positivity : 0≤2*π),
      Real.sq_sqrt (by positivity : 0≤2*Y⁻¹/π), inv_pow, Real.sq_sqrt hY.le]
    field_simp [Real.pi_ne_zero, hY.ne']
  have hp : √Y * √(√Y) = Y^(3/4:ℝ) := by
    rw [Real.sqrt_eq_rpow (√Y), Real.sqrt_eq_rpow Y, ← Real.rpow_mul hY.le, ← Real.rpow_add hY]
    norm_num
  have hb := normalized_principal_budget hGRH hN hq (show 0<Y⁻¹ by positivity) hw
  let B : ℝ := ‖∑' z : NontrivialZero, (analyticOrderNatAt riemannZeta z.val:ℂ) *
        K (Z Y⁻¹ w) z.val‖
  let A : ℝ := |(ArithmeticFunction.moebius q : ℝ)|/(q.totient:ℝ)
  change A * (√(2*π)/2) * (√(2*Y⁻¹/π)*B) /
    (√(√Y)*Real.log Y) ≤ _ at hb
  rw [mul_assoc A, ← mul_assoc (√(2*π)/2), hf] at hb
  have hh := (div_le_iff₀ (mul_pos hss hL)).mp hb
  have hh' := mul_le_mul_of_nonneg_left hh hS.le
  change A*B ≤ (1/100000000:ℝ)*(Y^(3/4:ℝ)*Real.log Y)
  rw [←hp]
  calc
    A*B = √Y*(A*((√Y)⁻¹*B)) := by field_simp [hS.ne']
    _ ≤ √Y*((1/100000000:ℝ)*(√(√Y)*Real.log Y)) := hh'
    _ = _ := by ring

#print axioms principal_budget_physical
#print axioms normalized_principal_budget
end
end GBLinnikCentralPrincipalGamma
