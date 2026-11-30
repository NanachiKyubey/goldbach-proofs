import GBLinnikWeilMediumSharp
import GBLinnikWeilMediumSharpWeight
import GBLinnikWeilSaturatedRow

open Real Set MeasureTheory
namespace GBLinnikWeilMediumSharpBound
open GBLinnikSmallScalar GBLinnikSmallJoint GBLinnikSmallHNumeric GBLinnikSmallHShape
open GBLinnikWeilGeneralRowBound GBLinnikWeilMediumSharpWeight GBLinnikWeilMediumSharp GBLinnikWeilCentralGrid
open GBLinnikWeilActualArchimedean GBLinnikWeilCentralTransfer
open GBLinnikMajorAnalyticCompletedZeros GBLinnikMajorAnalyticHadamardInputs
open GBLinnikWeilEndpoint GBLinnikWeilJointShape
open GBLinnikSmallRowBound (Scale)

theorem medium_integral {u L U : ℝ} (hu : 0 < u) (hL : 50 ≤ L) (hU : 6 ≤ U)
    (hS : U=2*π/(u*cD^2)) :
    (∫ t in Ioi (0:ℝ), G U t*scriptRhs u cD (9/2) 5.69300021 L t)/π ≤
       (0.614*1.481+1.057/50)*√U/π := by
  have hL₀ : 0 < L := by linarith
  have hU₀ : 0 < U := by linarith
  have hI := (script_integrable hU₀ u cD L hL₀).integrableOn (s:=Ioi 0)
  have hH := H_ints (delta_pos U) (delta_le hU₀.le)
  have hF : IntegrableOn (fun t => 0.614*H (delta U) t + (1/(U*50))*(t*H (delta U) t))
      (Ioi 0) := (hH.1.const_mul _).add (hH.2.const_mul _)
  have hM := setIntegral_mono_on hI hF measurableSet_Ioi (fun t ht => by
    have ht' : 0 < t := ht
    have hG : G U t ≤ H (delta U) t := by
      unfold G
      rw [abs_of_pos ht']
      unfold maxJoint
      refine csSup_le ⟨joint t 0,⟨0,⟨le_rfl,hU₀.le⟩,rfl⟩⟩ ?_
      rintro _ ⟨v,hv,rfl⟩
      exact dominates_joint hv.1 hv.2 ht'.le
    have hr := actual_medium_weight hU hu hS hL ht'.le
    have hR : 0 ≤ scriptRhs u cD (9/2) 5.69300021 L t := by unfold scriptRhs; positivity
    have h := mul_le_mul hG hr hR (H_nonneg ..)
    refine h.trans_eq ?_
    ring)
  rw [integral_add (hH.1.const_mul _) (hH.2.const_mul _),integral_const_mul,integral_const_mul] at hM
  have hMs := sharp_moments hU
  have hM' := add_le_add
    (mul_le_mul_of_nonneg_left hMs.1 (show (0:ℝ)≤0.614 by norm_num))
    (mul_le_mul_of_nonneg_left hMs.2 (show (0:ℝ)≤1/(U*50) by positivity))
  apply div_le_div_of_nonneg_right ((hM.trans hM').trans_eq ?_) Real.pi_pos.le
  field_simp

theorem medium_scalar {u U : ℝ} (hu : 0 < u) (hU : 6 ≤ U) (hS : U=2*π/(u*cD^2)) :
    (√(u*cD)*√(2*π)/2)*
       ((0.14:ℝ)*0.614+1.10*((0.614*1.481+1.057/50)*√U/π)) ≤ 0.75 := by
  have hq : 0 < u*cD^2 := by positivity [show 0 < cD by norm_num [cD]]
  have hv : u ≤ 0.198 := by
    rw [hS] at hU
    have hh := (le_div_iff₀ hq).1 hU
    norm_num [cD] at hh ⊢
    linarith [Real.pi_lt_d6]
  have ht : √(u*cD) ≤ (0.675:ℝ) := by
    apply (Real.sqrt_le_iff).2
    norm_num [cD]
    linarith
  have hp : √(2*π) ≤ (2.507:ℝ) := by
    apply (Real.sqrt_le_iff).2
    norm_num
    linarith [Real.pi_lt_d6]
  have hPref : √(u*cD)*√(2*π)/2 ≤ (0.847:ℝ) := by
    have h := mul_le_mul ht hp (Real.sqrt_nonneg _) (by norm_num)
    linarith
  have hN := normalizer hu hS
  have hD : (1.516:ℝ) ≤ √cD :=
    (Real.le_sqrt (by norm_num) (by norm_num [cD])).2 (by norm_num [cD])
  have hh : (√cD)⁻¹ ≤ (1.516:ℝ)⁻¹ :=
    (inv_le_inv₀ (by linarith) (by norm_num)).mpr hD
  have he : (√(u*cD)*√(2*π)/2)*1.10*((0.614*1.481+1.057/50)*√U/π) =
      (√cD)⁻¹*(1.10*(0.614*1.481+1.057/50)) := by
    rw [← hN]
    ring
  rw [mul_add,← mul_assoc _ 1.10,he]
  have hF := mul_le_mul_of_nonneg_right hPref (show (0:ℝ) ≤ 0.14*0.614 by norm_num)
  have hG := mul_le_mul_of_nonneg_right hh (show (0:ℝ) ≤ 1.10*(0.614*1.481+1.057/50) by norm_num)
  linarith only [hF,hG]

theorem medium_actual {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hp : χ.IsPrimitive) (hGRH : rightNonvanishing)
    {u L U Y : ℝ} (hu : 0 < u) (hL : 50 ≤ L) (hU : 6 ≤ U)
    (hS : U=2*π/(u*cD^2)) (hY : 1 < Y) (hLY : L ≤ log Y)
    (hQ : (q:ℝ) ≤ u*cD*√Y)
    :
    Summable (fun z : zeros χ => (analyticOrderNatAt χ.LFunction z.val : ℝ)*G U z.val.im) ∧
    Scale u Y*(∑' z : zeros χ, (analyticOrderNatAt χ.LFunction z.val : ℝ)*G U z.val.im) ≤ 0.75 := by
  have hMajor (t : ℝ) : G U t ≤ (0.14:ℝ)*W t+1.10*conv U t := by
    have hh := GBLinnikWeilSaturatedRow.all_large_width U (by linarith) t
    convert hh using 2 <;> norm_num
  apply actual_row χ hχ hp hGRH hu (v:=u) (c:=0.14) (α:=1.10) le_rfl hY (by linarith) hLY hQ
    (by linarith) (by norm_num) (by norm_num)
    (B:=0.614) (C:=(0.614*1.481+1.057/50)*√U/π)
  · simpa using actual_medium_weight hU hu hS hL (show (0:ℝ)≤0 by norm_num)
  · exact medium_integral hu hL hU hS
  · positivity
  · exact medium_scalar hu hU hS
  · exact hMajor

#print axioms medium_actual
end GBLinnikWeilMediumSharpBound
