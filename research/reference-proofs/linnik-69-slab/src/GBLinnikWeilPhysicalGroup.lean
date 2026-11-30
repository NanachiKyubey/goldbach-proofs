import GBLinnikWeilLastParameters
import GBLinnikWeilGeneralRowBound

open Real Set MeasureTheory
namespace GBLinnikWeilPhysicalGroup
open GBLinnikWeilCentralGrid GBLinnikWeilLogWeight
open GBLinnikSmallScalar (cD)
open GBLinnikSmallPhysicalParameters
open GBLinnikSmallRowBound (Scale)
open GBLinnikWeilGeneralRowBound GBLinnikWeilLastParameters
open GBLinnikWeilIntegralWeights GBLinnikWeilAtanCertificate
open GBLinnikWeilCentralTransfer GBLinnikWeilActualArchimedean
open GBLinnikMajorAnalyticCompletedZeros GBLinnikMajorAnalyticHadamardInputs

theorem denominator_cap {u a U : ℝ} (ha : 0 < a) (hu : a ≤ u)
    (hU : 2*(piHi:ℝ)/(a*cD^2) ≤ U) : 2*π/(u*cD^2) ≤ U := by
  have hc : 0 < cD := by norm_num [cD]
  have hD : 0 < a*cD^2 := by positivity
  have h : a*cD^2 ≤ u*cD^2 := mul_le_mul_of_nonneg_right hu (sq_nonneg _)
  refine le_trans ?_ hU
  have h' := div_le_div_of_nonneg_left (show 0 ≤ 2*π by positivity) hD h
  exact h'.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    GBLinnikWeilTailMassNumerical.piH (by norm_num)) hD.le)

theorem center_rhs {v b : ℝ} (hv : 0 < v)
    (hb : v*cD/(2*(piLo:ℝ)) ≤ exp (b-5.69300021)) :
    log (v*cD)+5.69300021-log (2*π) ≤ b := by
  have hc : 0 < cD := by norm_num [cD]
  have hp : (0:ℝ) < 2*(piLo:ℝ) := by norm_num [piLo]
  have hh := (div_le_div_of_nonneg_left (mul_pos hv hc).le hp
    (mul_le_mul_of_nonneg_left GBLinnikWeilTailMassNumerical.piL (by norm_num))).trans hb
  have h := Real.log_le_log (div_pos (mul_pos hv hc) (by positivity : 0 < 2*π)) hh
  rw [log_exp,log_div (mul_pos hv hc).ne' (by positivity)] at h
  linarith

theorem scalar_cap {v s : ℝ} (hv : 0 ≤ v) (hs : 0 ≤ s)
    (h : v*cD*(piHi:ℝ)/2 ≤ s^2) :
    √(v*cD)*√(2*π)/2 ≤ s := by
  have hc : 0 ≤ cD := by norm_num [cD]
  apply (sq_le_sq₀ (by positivity) hs).mp
  rw [div_pow,mul_pow,Real.sq_sqrt (mul_nonneg hv hc),Real.sq_sqrt (by positivity : 0≤2*π)]
  have hh := mul_le_mul_of_nonneg_left GBLinnikWeilTailMassNumerical.piH (mul_nonneg hv hc)
  nlinarith only [hh,h]

theorem RHS_at_zero {b B : ℝ}
    (hB : (1/2:ℝ)+max 0 (b+1.01/2)/51.11 ≤ B) :
    weight b 2.73739 51.11 0 ≤ B := by
  have h := log_upper_fast (x:=2.73739) (h:=1.01)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply weight_upper (j:=1.01) (by norm_num)
  · norm_num at h ⊢
    exact h
  · exact hB

theorem physical_group {N : ℕ} (hN : (2^13-2)*2^61+4*10^18 < N)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hp : χ.IsPrimitive) (hGRH : rightNonvanishing)
    {a u v U b α B I s : ℝ} (ha : 0 < a) (hu : a ≤ u) (hv : u ≤ v)
    (hY : 1 < Yof N) (hQ : (q:ℝ) ≤ u*cD*√(Yof N))
    (hU : 1 ≤ U) (hUc : 2*(piHi:ℝ)/(a*cD^2) ≤ U)
    (hb : v*cD/(2*(piLo:ℝ)) ≤ exp (b-5.69300021))
    (hB : (1/2:ℝ)+max 0 (b+1.01/2)/51.11 ≤ B) (hα : 0 ≤ α)
    (hI : (∫ t in Ioi (0:ℝ), G U t*weight b 2.73739 51.11 t)/π ≤ I)
    (hBI : 0 ≤ 0.14*B+α*I) (hs : 0 ≤ s) (hSc : v*cD*(piHi:ℝ)/2 ≤ s^2)
    (hK : s*(0.14*B+α*I) ≤ 0.758)
    (hMajor : ∀ t, G U t ≤ (0.14:ℝ)*W t+α*conv U t) :
    let U₀ := 2*π/(u*cD^2)
    Summable (fun z : zeros χ => (analyticOrderNatAt χ.LFunction z.val : ℝ)*G U₀ z.val.im) ∧
    Scale u (Yof N)*(∑' z : zeros χ,
      (analyticOrderNatAt χ.LFunction z.val : ℝ)*G U₀ z.val.im) ≤ 0.758 := by
  intro U₀
  have huc := ha.trans_le hu
  have hvc := huc.trans_le hv
  have hu₀ : 0 < U₀ := by
    dsimp [U₀]
    positivity [show 0 < cD by norm_num [cD]]
  have hUC : U₀ ≤ U := denominator_cap ha hu hUc
  have hR (t : ℝ) := parameter_weight huc hv (center_rhs hvc hb) row_c (by norm_num : 0< (51.11:ℝ)) t
  have hB' := (hR 0).trans (RHS_at_zero hB)
  have hW := GBLinnikWeilIntegralParameters.cutoff_conditions U hU
  have hL₀ : (0:ℝ) < 51.11 := by norm_num
  have hT₀ : 0 < U := by linarith
  have ht := (script_integrable hT₀ u cD 51.11 hL₀).integrableOn (s:=Ioi 0)
  have hww := GBLinnikWeilIntegralGrid.half_integrable (b:=b) hT₀.le
    (by norm_num : (0:ℝ)<2.73739) hL₀ hW.1 hW.2.1 hW.2.2
  have hI' : (∫ t in Ioi (0:ℝ), G U t*scriptRhs u cD (9/2) 5.69300021 51.11 t)/π ≤ I := by
    refine le_trans ?_ hI
    apply div_le_div_of_nonneg_right _ Real.pi_pos.le
    exact integral_mono ht hww (fun t => mul_le_mul_of_nonneg_left (hR t) (G_nonneg hT₀.le t))
  have hKa := (mul_le_mul_of_nonneg_right (scalar_cap hvc.le hs hSc) hBI).trans hK
  have h := actual_row χ hχ hp hGRH huc hv hY hL₀ (frozen_log hN) hQ hT₀
    (by norm_num) hα hB' hI' hBI hKa hMajor
  have hG (t : ℝ) : G U₀ t ≤ G U t :=
    GBLinnikWeilIntegralParameters.joint_mono_U hu₀.le hUC _
  have h0 (z : zeros χ) : 0 ≤ (analyticOrderNatAt χ.LFunction z.val : ℝ)*G U₀ z.val.im :=
    mul_nonneg (by positivity) (G_nonneg hu₀.le _)
  have hm (z : zeros χ) :
      (analyticOrderNatAt χ.LFunction z.val : ℝ)*G U₀ z.val.im ≤
      (analyticOrderNatAt χ.LFunction z.val : ℝ)*G U z.val.im :=
    mul_le_mul_of_nonneg_left (hG _) (by positivity)
  have hS := Summable.of_nonneg_of_le h0 hm h.1
  have hnn : 0 ≤ Scale u (Yof N) := by unfold Scale; positivity [Real.log_pos hY]
  exact ⟨hS,(mul_le_mul_of_nonneg_left (hS.tsum_le_tsum hm h.1) hnn).trans h.2⟩

#print axioms physical_group
end GBLinnikWeilPhysicalGroup
