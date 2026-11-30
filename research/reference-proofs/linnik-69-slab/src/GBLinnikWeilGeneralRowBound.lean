import GBLinnikWeilCentralTransfer
import GBLinnikWeilIntegralParameters
import GBLinnikSmallRowBound
import GBLinnikWeilActualVarianceJensen

open Set MeasureTheory
namespace GBLinnikWeilGeneralRowBound
open GBLinnikWeilActualArchimedean GBLinnikWeilCentralGrid
open GBLinnikMajorAnalyticCompletedZeros GBLinnikMajorAnalyticHadamardInputs
open GBLinnikWeilCentralTransfer GBLinnikWeilLogWeight
open GBLinnikSmallScalar (cD)
open GBLinnikSmallRowBound (Scale)
open GBLinnikWeilIntegralParameters

theorem parameter_weight {u U b c L : ℝ} (hu : 0 < u) (hU : u ≤ U)
    (hb : Real.log (U*cD)+5.69300021-Real.log (2*Real.pi) ≤ b)
    (hc : (Real.pi/(9/2))^2+9/4 ≤ c) (hL : 0 < L) (t : ℝ) :
    scriptRhs u cD (9/2) 5.69300021 L t ≤ weight b c L t := by
  have hcp : 0 < cD := by norm_num [cD]
  have h := Real.log_le_log (mul_pos hu hcp) (mul_le_mul_of_nonneg_right hU hcp.le)
  have hbb : Real.log (u*cD)+5.69300021-Real.log (2*Real.pi) ≤ b := by linarith
  have hp := weight_mono_params hbb (show 0 < (Real.pi/(9/2))^2+9/4 by positivity)
    hc hL le_rfl t
  convert hp using 2
  unfold weight scriptRhs
  ring_nf

theorem actual_row {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hp : χ.IsPrimitive) (hGRH : rightNonvanishing)
    {u v Y L U c α B C K : ℝ} (hu : 0 < u) (huv : u ≤ v)
    (hY : 1 < Y) (hL : 0 < L) (hLY : L ≤ Real.log Y)
    (hQ : (q:ℝ)≤u*cD*Real.sqrt Y)
    (hU : 0 < U) (hc : 0 ≤ c) (hα : 0 ≤ α)
    (hB : scriptRhs u cD (9/2) 5.69300021 L 0 ≤ B)
    (hC : (∫ t in Ioi (0:ℝ), G U t * scriptRhs u cD (9/2) 5.69300021 L t)/Real.pi ≤ C)
    (hBC : 0 ≤ c*B+α*C)
    (hK : (Real.sqrt (v*cD)*Real.sqrt (2*Real.pi)/2)*(c*B+α*C) ≤ K)
    (hMajor : ∀ t, G U t ≤ c*W t+α*conv U t) :
    Summable (fun z : zeros χ => (analyticOrderNatAt χ.LFunction z.val : ℝ)*G U z.val.im) ∧
    Scale u Y*(∑' z : zeros χ, (analyticOrderNatAt χ.LFunction z.val : ℝ)*G U z.val.im) ≤ K := by
  have hLog := Real.log_pos hY
  have hD : 0 < cD := by norm_num [cD]
  have hI := script_integrable hU u cD L hL
  have h := actual_nonprincipal χ hχ hp hGRH u cD Y L U c α
    hu hD hY hL hLY hQ hU.le hc hα hI hMajor
  refine ⟨h.1,?_⟩
  have hB' := mul_le_mul_of_nonneg_left hB hc
  have hC' := mul_le_mul_of_nonneg_left hC hα
  have hZ : (∑' z : zeros χ, (analyticOrderNatAt χ.LFunction z.val : ℝ)*G U z.val.im)
      ≤ Real.log Y*(c*B+α*C) := h.2.trans (mul_le_mul_of_nonneg_left
    (by rw [mul_div_assoc]; exact add_le_add hB' hC') hLog.le)
  have hf : Scale u Y * (Real.log Y*(c*B+α*C)) =
      (Real.sqrt (u*cD)*Real.sqrt (2*Real.pi)/2)*(c*B+α*C) := by
    unfold Scale
    field_simp
  have hSc : 0 ≤ Scale u Y := by unfold Scale; positivity
  apply (mul_le_mul_of_nonneg_left hZ hSc).trans
  rw [hf]
  apply le_trans _ hK
  have hs := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right huv hD.le)
  have hx := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (2*Real.pi))) (by norm_num : (0:ℝ) ≤ 2)
  exact mul_le_mul_of_nonneg_right hx hBC

#print axioms parameter_weight
#print axioms actual_row
end GBLinnikWeilGeneralRowBound
