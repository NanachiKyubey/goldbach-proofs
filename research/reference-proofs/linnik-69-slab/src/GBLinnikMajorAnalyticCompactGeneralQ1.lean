import GBLinnikMajorAnalyticCompactGeneralCharge
import GBLinnikMajorAnalyticCompactPrimeLocalCharge

open Set MeasureTheory Finset
namespace GBLinnikMajorAnalyticCompactGeneralQ1
open GBLinnikMajorAnalyticCompactGeneralCharge
open GBLinnikMajorAnalyticCompactAggregate
open GBLinnikMajorAnalyticCompactTwins GBLinnikMajorAnalyticCompactPrimePower
open GBLinnikMajorAnalyticCompactFullQ
open GBLinnikMajorAnalyticCompactModelEnergy
open GBLinnikMajorAnalyticCompactWeightedTail (betaUnit)
open GBLinnikMajorAnalyticCompactDiscrete (moebiusRatio)
open GBLinnikMajorAnalyticCompactRiemann (discreteMain)
open GBLinnikMajorAnalyticCompletedZeros
open GBLinnikMajorAnalyticCompactAssembly (paramN)
open GBLinnikMajorAnalyticCompactProfile (shiftRate)
open GBLinnikMajorAnalyticCompactQuadraticCharge
open GBLinnikMajorAnalyticCompactPrimeLocalCharge
noncomputable section

local instance : NeZero 1 := ⟨by decide⟩
theorem general_q1_charge {N : ℕ} (hn20 : 10^20≤N) (hGRH : rightNonvanishing)
    {L U Y δ : ℝ} (hL : 0≤L) (hL2 : 2*L≤1) (hU0 : 60≤U)
    (hQU : (1:ℝ)*U≤Y) (hU : U≤(N:ℝ)^(1/4:ℝ))
    (hShift : 2*Real.pi*L/paramN N+16*shiftRate≤U)
    (B : Set ℝ) (hB : MeasurableSet B) [IsFiniteMeasure (volume.restrict B)]
    (s : Finset (ZMod 1)) (M w : ℝ→ℂ)
    (hw : ∀ᵐ x ∂volume.restrict B, ‖w x‖≤1)
    (hI : IntegrableOn (fun β => ‖oddLambda N β-M β‖^2) B)
    (hFS : MemLp (fun β => ‖oddPrime N β-M β‖) 2 (volume.restrict B))
    (hFM : MemLp (fun β => ‖M β‖) 2 (volume.restrict B))
    (hVol : volume.real B≤4*L)
    (hPullE : (∫ β in B, ‖oddLambda N β-M β‖^2) =
      2*(arcNorm s L (oddLambdaCentered N))^2)
    (hPullM : (∫ β in B, ‖M β‖^2) =
      2*(∫ β in -L..L, ∑ _a ∈ s,
        ‖moebiusRatio 1*discreteMain N β‖^2)) :
    ‖∫ β in B, w β*((oddPrime N β)^2-(M β)^2)‖/((3/4:ℝ)*N)+betaUnit δ
      ≤ cost 1 (jLocal N 1 L U Y (4*L)) δ := by
  have hn4 : 4≤N := by omega
  have hNr : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hs (a : ZMod 1) (_ : a∈s) : a.val.Coprime 1 := Nat.coprime_one_right _
  have hA := oddLambda_arc_paper_budget s hs hGRH hn20 (show (1:ℕ)≤2^100 by norm_num)
    hL hU0 hQU hU hShift
  have hAC : √(∫ β in B, ‖oddLambda N β-M β‖^2)≤
      √(2:ℝ)*localBound N 1 L U Y := by
    rw [hPullE,Real.sqrt_mul (by norm_num : (0:ℝ)≤2),Real.sqrt_sq (show 0≤arcNorm s L (oddLambdaCentered N) by unfold arcNorm; positivity)]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    simpa using hA
  have hVR : (volume.restrict B).real univ≤4*L := by
    unfold Measure.real
    rw [Measure.restrict_apply_univ]
    exact hVol
  have hj0 := charge_local hn4 (volume.restrict B) hVR M hI hAC
  have hj : √((∫ β in B, ‖oddPrime N β-M β‖^2)/((3/4:ℝ)*N)) ≤ jLocal N 1 L U Y (4*L) := by
    simpa [jLocal, amplitude] using hj0
  have hEnergy := model_arc_energy s hs (show 2<N by omega) hL hL2
  have hm2 : (∫ β in B, ‖M β‖^2)/((3/4:ℝ)*N)≤1 := by
    rw [hPullM]
    have hC : modelWeight 1=1 := by norm_num [modelWeight, squarefree_one]
    rw [hC,one_mul] at hEnergy
    apply (div_le_iff₀ (by positivity)).2
    linarith only [hEnergy]
  have hCharged := quadratic_charge (μ:=volume.restrict B) (oddPrime N) M w hw
    (show 0<(3/4:ℝ)*N by positivity) hFS hFM hm2 hj
  simpa only [cost, one_mul] using (add_le_add hCharged (le_rfl : betaUnit δ≤betaUnit δ))

end
end GBLinnikMajorAnalyticCompactGeneralQ1
#print axioms GBLinnikMajorAnalyticCompactGeneralQ1.general_q1_charge
