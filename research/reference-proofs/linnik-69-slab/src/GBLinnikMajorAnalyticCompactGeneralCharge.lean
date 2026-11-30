import GBLinnikMajorAnalyticCompactFirstCharge
import GBLinnikMajorAnalyticCompactPrimeLocalCharge
import GBLinnikMajorAnalyticCompactPhiNumeric
import GBLinnikMajorAnalyticCompactQuadraticCharge

open MeasureTheory Finset Set
namespace GBLinnikMajorAnalyticCompactGeneralCharge
set_option maxRecDepth 5000
set_option maxHeartbeats 5000000
open GBLinnikMajorAnalyticCompactPrimeLocalCharge
open GBLinnikMajorAnalyticCompactNormalization GBLinnikMajorAnalyticCompactAggregate
open GBLinnikMajorAnalyticCompactTwins GBLinnikMajorAnalyticCompactPrimePower
open GBLinnikMajorAnalyticCompactFullQ
open GBLinnikMajorAnalyticCompactModelEnergy GBLinnikMajorAnalyticCompactWeightedTail
open GBLinnikMajorAnalyticCompactDiscrete (moebiusRatio)
open GBLinnikMajorAnalyticCompactRiemann (discreteMain)
open GBLinnikMajorAnalyticCompletedZeros
open GBLinnikMajorAnalyticCompactAssembly (paramN)
open GBLinnikMajorAnalyticCompactProfile (shiftRate)
open GBLinnikMajorAnalyticCompactQuadraticCharge
noncomputable section
def modelCap (Q : ℕ) : ℝ := 1.298*(1+Real.log (Q:ℝ)/2)

def amplitude (N Q : ℕ) (L U Y : ℝ) : ℝ :=
  √(2:ℝ)*(((Q+1)/2:ℕ):ℝ)*localBound N Q L U Y

def jGlobal (N Q : ℕ) (L U Y : ℝ) : ℝ :=
  (amplitude N Q L U Y + √(pp N))/√((3/4:ℝ)*N)

def jLocal (N Q : ℕ) (L U Y R : ℝ) : ℝ :=
  (amplitude N Q L U Y + √R*(3*Real.log (N:ℝ)*√(N:ℝ)))/√((3/4:ℝ)*N)

def cost (W J delta : ℝ) : ℝ := 2*√W*J+J^2+W*betaUnit delta


theorem general_major_charge
    {N Q : ℕ} [NeZero Q] (hn20 : 10^20≤N) (hQ : Q≤2^100) (hGRH : rightNonvanishing)
    {L U Y δ : ℝ} (hL : 0≤L) (hL2 : 2*L≤1)
    (hU0 : 60≤U) (hQU : (Q:ℝ)*U≤Y)
    (hU : U≤(N:ℝ)^(1/4:ℝ)) (hShift : 2*Real.pi*L/paramN N+16*shiftRate≤U)
    (B : Set ℝ) (hB : MeasurableSet B)
    (s : ∀ j : Fin ((Q+1)/2), Finset (ZMod (2*j.val+1)))
    (hs : ∀ j a, a∈s j → a.val.Coprime (2*j.val+1))
    (M w : ℝ→ℂ) (hm : Measurable M)
    (hw : ∀ᵐ x ∂volume.restrict B, ‖w x‖≤1)
    (hI : IntegrableOn (fun β => ‖oddLambda N β-M β‖^2) B)
    (hFS : MemLp (fun β => ‖oddPrime N β-M β‖) 2 (volume.restrict B))
    (hFM : MemLp (fun β => ‖M β‖) 2 (volume.restrict B))
    (hSub : B⊆Ioc (-L) (-L+1))
    (hPullE : (∫ β in B, ‖oddLambda N β-M β‖^2) =
      2*(∑ j, (arcNorm (s j) L (oddLambdaCentered N))^2))
    (hPullM : (∫ β in B, ‖M β‖^2) =
      2*(∑ j, ∫ β in -L..L, ∑ _a ∈ s j,
        ‖moebiusRatio (2*j.val+1)*discreteMain N β‖^2)) :
    ‖∫ β in B, w β*((oddPrime N β)^2-(M β)^2)‖/((3/4:ℝ)*N)+modelCap Q*betaUnit δ
      ≤ cost (modelCap Q) (jGlobal N Q L U Y) δ := by
  have hn4 : 4≤N := by omega
  have hNr : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hA := oddLambda_major_energy hGRH hn20 hQ hL hU0 hQU hU hShift s hs
  have hLoc : 0≤localBound N Q L U Y := localBound_nonneg hL hU0 hQU
  have hAC : √(∫ β in B, ‖oddLambda N β-M β‖^2)≤ amplitude N Q L U Y := by
    rw [hPullE]
    have hSM := Real.sqrt_le_sqrt hA
    have hK : (0:ℝ)≤(((Q+1)/2:ℕ):ℝ) := by positivity
    unfold amplitude
    simpa only [mul_assoc,Real.sqrt_mul (show 0≤(2:ℝ) by norm_num),
      Real.sqrt_mul (sq_nonneg ((((Q+1)/2:ℕ):ℝ))),
      Real.sqrt_sq hK,Real.sqrt_sq hLoc] using hSM
  have hj : √((∫ β in B, ‖oddPrime N β-M β‖^2)/((3/4:ℝ)*N))≤jGlobal N Q L U Y :=
    charge_prime_powers hn4 B hB hSub M hm (by unfold amplitude; positivity) hI hAC
  have hEnergy := model_odd_twin_energy (show 2<N by omega) hL hL2 s hs
  have hm2 : (∫ β in B, ‖M β‖^2)/((3/4:ℝ)*N)≤modelCap Q := by
    rw [hPullM]
    have hCap : (∑ j : Fin ((Q+1)/2), modelWeight (2*j.val+1))≤modelCap Q := by
      unfold modelCap
      rw [show Real.log (Q:ℝ)/2=(1/2)*Real.log (Q:ℝ) by ring]
      exact GBLinnikMajorAnalyticCompactPhiNumeric.modelWeight_sum_le (Q:=Q) (NeZero.pos Q)
    rw [show ((3/4:ℝ)*N)=(3:ℝ)*N/4 by ring]
    change (2*(∑ j, ∫ β in -L..L, ∑ _a ∈ s j,
      ‖moebiusRatio (2*j.val+1)*discreteMain N β‖^2))/((3:ℝ)*N/4) ≤ modelCap Q
    exact le_trans hEnergy hCap
  have hCharged := quadratic_charge (μ:=volume.restrict B) (oddPrime N) M w hw
    (show 0<(3/4:ℝ)*N by positivity) hFS hFM hm2 hj
  exact add_le_add hCharged le_rfl

end
end GBLinnikMajorAnalyticCompactGeneralCharge
#print axioms GBLinnikMajorAnalyticCompactGeneralCharge.general_major_charge
