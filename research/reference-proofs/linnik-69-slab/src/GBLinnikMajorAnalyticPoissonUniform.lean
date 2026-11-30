import GBLinnikMajorAnalyticPoissonHeadEnergy
import Mathlib.Analysis.Normed.Group.FunctionSeries

open MeasureTheory Finset Set Complex
namespace GBLinnikMajorAnalyticPoissonUniform
open GBLinnikMajorAnalyticAmplitude GBLinnikMajorAnalyticWindowFrozen
  GBLinnikMajorAnalyticSpectralSummability GBLinnikMajorAnalyticRowsRepeated
open GBLinnikMajorAnalyticCompletedZeros GBLinnikMajorAnalyticPrincipalBudget
open GBLinnikMajorAnalyticXiRow XiZeros GBLinnikMajorAnalyticGlobalRow

noncomputable section

/-- The analytic Γ packet is continuous on every compact nonnegative angle
interval, not just almost-everywhere in each window. -/
theorem packet_continuousOn {ι : Type*} (γ : ι → ℝ) (c : ι → ℂ) (hc : ∀ i, ‖c i‖≤1)
    (hR : Summable (fun i => 4/(4+(γ i)^2))) {ε : ℝ} (hε : |ε|≤1) (b : ℝ) :
    ContinuousOn (fun x => ∑' i, c i * amp ε (γ i) x * phase (-γ i) x) (Icc 0 b) := by
  let g (i : ι) := Real.sqrt (2*Real.pi)*Real.exp (-Real.exp (-b)*|γ i|)
  have hh : Summable g := (exp_summable γ hR (Real.exp_pos (-b))).mul_left _
  refine continuousOn_tsum (fun i => ?_) hh (fun i v hv => ?_)
  · have ht : Continuous GBLinnikMajorAnalyticLogAngle.theta := by
      unfold GBLinnikMajorAnalyticLogAngle.theta
      fun_prop
    apply Continuous.continuousOn
    unfold amp phase
    fun_prop
  · simp only [norm_mul,phase_norm,mul_one]
    apply (mul_le_of_le_one_left (norm_nonneg _) (hc i)).trans
    apply (amp_norm_decay hv.1 hε _).trans
    dsimp [g]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg (Real.exp_le_exp.mpr (by linarith [hv.2])))
      (abs_nonneg _)

theorem nonprincipal_continuousOn {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hp : χ.IsPrimitive) (hGRH : rightNonvanishing)
    (ε : ℝ) (hε : |ε| ≤ 1) (c : Repeated χ → ℂ) (hc : ∀ i, ‖c i‖ ≤ 1) (b : ℝ) :
    let γ := @GBLinnikMajorAnalyticActualWindow.ordinate q _ χ
    ContinuousOn (fun x => ∑' i, c i * amp ε (γ i) x * phase (-γ i) x) (Icc 0 b) := by
  intro γ
  apply packet_continuousOn γ c hc _ hε
  have h := (primitive_repeat_row χ hχ hp hGRH 0).summable
  simpa only [γ,GBLinnikMajorAnalyticActualWindow.ordinate,zero_sub,neg_sq] using h

theorem principal_continuousOn (hGRH : rightNonvanishing)
    (ε : ℝ) (hε : |ε| ≤ 1) (c : RepeatedXi → ℂ) (hc : ∀ i, ‖c i‖ ≤ 1) (b : ℝ) :
    let γ := GBLinnikMajorAnalyticPrincipalWindow.ordinate
    ContinuousOn (fun x => ∑' i, c i * amp ε (γ i) x * phase (-γ i) x) (Icc 0 b) := by
  intro γ
  apply packet_continuousOn γ c hc _ hε
  have h := xi_row hGRH (σ:=5/2) (by norm_num) 0
  norm_num [lorentz] at h
  have h' := repeat_hasSum (fun z : NontrivialZero => analyticOrderNatAt riemannZeta z.val)
    (fun z => 4/(4+(z.val.im)^2)) (fun _ => by positivity) h
  exact h'.summable

end
end GBLinnikMajorAnalyticPoissonUniform
#print axioms GBLinnikMajorAnalyticPoissonUniform.nonprincipal_continuousOn
#print axioms GBLinnikMajorAnalyticPoissonUniform.principal_continuousOn
