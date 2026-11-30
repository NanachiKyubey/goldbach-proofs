import GBLinnikWeilIntegralLastRow
import GBLinnikWeilLastParameters
import GBLinnikWeilCentralTransfer

open Set MeasureTheory
namespace GBLinnikWeilLastBound
open GBLinnikWeilActualArchimedean GBLinnikWeilCentralGrid GBLinnikWeilLogWeight
open GBLinnikWeilLastParameters GBLinnikSmallPhysicalParameters GBLinnikWeilIntegralWeights
open GBLinnikWeilCentralTransfer
open GBLinnikMajorAnalyticCompletedZeros GBLinnikMajorAnalyticHadamardInputs

theorem weight_zero : weight 4.68804 2.73739 51.11 0 ≤ (0.602:ℝ) := by
  have h := log_upper_fast (x:=2.73739) (h:=1.01)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply weight_upper (j:=1.01) (by norm_num)
  · norm_num at h ⊢
    exact h
  · norm_num

theorem scalar_factor {u : ℝ} (_hu : 0 ≤ u) (hu' : u ≤ 1) :
    Real.sqrt (u*2.3)*Real.sqrt (2*Real.pi)/2 ≤ (1.902:ℝ) := by
  have h1 : Real.sqrt (u*2.3) ≤ (1.517:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    norm_num at *
    constructor!; linarith
  have h2 : Real.sqrt (2*Real.pi) ≤ (2.507:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    norm_num
    linarith [Real.pi_lt_d6]
  have h := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by norm_num)
  linarith

theorem actual_bound {N : ℕ} (hN : (2^13-2)*2^61+4*10^18<N) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (hp : χ.IsPrimitive) (hGRH : rightNonvanishing)
    {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1)
    (hY : 1 < Yof N) (hQY : (q:ℝ)≤u*2.3*Real.sqrt (Yof N))
    (hMajor : ∀ t, G (5/4) t ≤ (0.14:ℝ)*W t+1.034*conv (5/4) t) :
    Summable (fun z : zeros χ => (analyticOrderNatAt χ.LFunction z.val : ℝ)*G (5/4) z.val.im) ∧
    (Real.sqrt (u*2.3)*Real.sqrt (2*Real.pi)/(2*Real.log (Yof N))) *
      (∑' z : zeros χ, (analyticOrderNatAt χ.LFunction z.val : ℝ)*G (5/4) z.val.im)
      < (0.758:ℝ) := by
  let Y := Yof N
  let R := scriptRhs u 2.3 (9/2) 5.69300021 (Real.log Y)
  have hLog : 0 < Real.log Y := Real.log_pos hY
  have hI := script_integrable (U:=(5/4:ℝ)) (by norm_num) u 2.3 (Real.log Y) hLog
  have hh := actual_nonprincipal χ hχ hp hGRH u 2.3 Y (Real.log Y) (5/4) 0.14 1.034
    hu (by norm_num) hY hLog le_rfl hQY (by norm_num) (by norm_num) (by norm_num) hI hMajor
  have hw := GBLinnikWeilIntegralParameters.cutoff_conditions (5/4:ℝ) (by norm_num)
  have hj := GBLinnikWeilIntegralGrid.half_integrable (U:=(5/4:ℝ)) (b:=4.68804)
    (by norm_num) (by norm_num : (0:ℝ)<2.73739) (by norm_num : (0:ℝ)<51.11)
    hw.1 hw.2.1 hw.2.2
  have hJ : (∫ t in Ioi (0:ℝ), G (5/4) t*R t)/Real.pi ≤ 0.3020223 := by
    refine le_trans ?_ (GBLinnikWeilIntegralLastRow.certified.trans (show (3020223/10000000:ℝ) ≤ 0.3020223 by norm_num))
    apply div_le_div_of_nonneg_right _ Real.pi_pos.le
    apply integral_mono hI.integrableOn hj
    intro t
    exact mul_le_mul_of_nonneg_left (row_rhs hN hu hu' t) (G_nonneg (by norm_num) t)
  have hR : R 0 ≤ 0.602 := (row_rhs hN hu hu' 0).trans weight_zero
  have hB : (∑' z : zeros χ, (analyticOrderNatAt χ.LFunction z.val : ℝ)*G (5/4) z.val.im)
         ≤ Real.log Y*(0.14*0.602+1.034*0.3020223) := hh.2.trans (by
    have hJ' : 1.034*((∫ t in Ioi (0:ℝ), G (5/4) t*R t)/Real.pi) ≤ 1.034*0.3020223 :=
      mul_le_mul_of_nonneg_left hJ (by norm_num)
    have hR' := mul_le_mul_of_nonneg_left hR (show (0:ℝ)≤0.14 by norm_num)
    apply mul_le_mul_of_nonneg_left _ hLog.le
    unfold R at hJ' hR'
    rw [mul_div_assoc]
    linarith only [hJ',hR'])
  refine ⟨hh.1,?_⟩
  change (Real.sqrt (u*2.3)*Real.sqrt (2*Real.pi)/(2*Real.log Y)) * _ < _
  apply (mul_le_mul_of_nonneg_left hB (by positivity)).trans_lt
  rw [show Real.sqrt (u*2.3)*Real.sqrt (2*Real.pi)/(2*Real.log Y) *
      (Real.log Y*(0.14*0.602+1.034*0.3020223)) =
      (Real.sqrt (u*2.3)*Real.sqrt (2*Real.pi)/2) *
        (0.14*0.602+1.034*0.3020223) by field_simp]
  exact (mul_le_mul_of_nonneg_right (scalar_factor hu.le hu') (by norm_num)).trans_lt (by norm_num)

#print axioms actual_bound
end GBLinnikWeilLastBound
