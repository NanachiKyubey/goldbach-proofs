import GBLinnikWeilPhysicalGroupRecords
import GBLinnikWeilMediumSharpBound
import GBLinnikWeilLastComplete

open Real Set MeasureTheory
namespace GBLinnikWeilCentralRoute
open GBLinnikWeilCentralGrid GBLinnikWeilJointShape GBLinnikWeilEndpoint GBLinnikWeilLogWeight
open GBLinnikSmallScalar GBLinnikSmallRowBound GBLinnikSmallPhysicalParameters
open GBLinnikWeilPhysicalGroupRecords GBLinnikWeilGroupData
open GBLinnikMajorAnalyticCompletedZeros GBLinnikMajorAnalyticHadamardInputs
open GBLinnikSmallJoint GBLinnikSmallHShape

theorem core_bound {N : ℕ} (hN : (2^13-2)*2^61+4*10^18 < N)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hp : χ.IsPrimitive) (hGRH : rightNonvanishing)
    {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) (hY : 1 < Yof N)
    (hQ : (q:ℝ) ≤ u*cD*√(Yof N))
    (hIntegrals : ∀ i : Fin 7, let j := groups i
      (∫ t in Ioi (0:ℝ), G (j.U:ℝ) t*weight (j.b:ℝ) 2.73739 51.11 t)/π ≤ (j.I:ℝ))
    (hMajors : ∀ i : Fin 7, let j := groups i
      ∀ t, G (j.U:ℝ) t ≤ 0.14*W t+(j.α:ℝ)*conv (j.U:ℝ) t) :
    let U := 2*π/(u*cD^2)
    Summable (fun z : zeros χ => (analyticOrderNatAt χ.LFunction z.val : ℝ)*G U z.val.im) ∧
    Scale u (Yof N)*(∑' z : zeros χ,
      (analyticOrderNatAt χ.LFunction z.val : ℝ)*G U z.val.im) ≤ 0.758 := by
  intro U
  have hU : 0 < U := by dsimp [U]; positivity [show 0<cD by norm_num [cD]]
  have hSc : 0 ≤ Scale u (Yof N) := by unfold Scale; positivity [Real.log_pos hY]
  by_cases hsmall : u ≤ 1/250
  · have h := actual_nonprincipal_bound χ hχ hp hGRH (u:=u) (U:=U) (L:=50)
      hu hsmall rfl hY le_rfl (lower_log hN) hQ
    have hLe (t : ℝ) : G U t ≤ H (delta U) |t| := by
      unfold G maxJoint
      refine csSup_le (s:=joint |t| '' Icc 0 U) ⟨joint |t| 0,⟨0,⟨le_rfl,hU.le⟩,rfl⟩⟩ ?_
      rintro _ ⟨v,hv,rfl⟩
      exact dominates_joint hv.1 hv.2 (abs_nonneg _)
    have h₀ (z : zeros χ) :
        0 ≤ (analyticOrderNatAt χ.LFunction z.val : ℝ)*G U z.val.im :=
      mul_nonneg (by positivity) (G_nonneg hU.le _)
    have hm (z : zeros χ) :
        (analyticOrderNatAt χ.LFunction z.val : ℝ)*G U z.val.im ≤
        (analyticOrderNatAt χ.LFunction z.val : ℝ)*H (delta U) |z.val.im| :=
      mul_le_mul_of_nonneg_left (hLe _) (by positivity)
    have hh := Summable.of_nonneg_of_le h₀ hm h.1
    refine ⟨hh,(mul_le_mul_of_nonneg_left (hh.tsum_le_tsum hm h.1) hSc).trans ?_⟩
    exact h.2.le.trans (by norm_num)
  by_cases hm : u ≤ 0.1979
  · have h := GBLinnikWeilMediumSharpBound.medium_actual χ hχ hp hGRH (u:=u) (U:=U) (L:=50)
      hu le_rfl (medium_U hu hm) rfl hY (lower_log hN) hQ
    exact ⟨h.1,h.2.trans (by norm_num)⟩
  obtain ⟨i,hi⟩ := covers (le_of_not_ge hm) hu'
  exact (groups i).sound hN χ hχ hp hGRH (all_checked i) hi hY hQ
    (hIntegrals i) (hMajors i)

#print axioms core_bound
end GBLinnikWeilCentralRoute
