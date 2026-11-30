import GBLinnikMajorAnalyticSpectralSummability
import GBLinnikMajorAnalyticPrincipalWindow

open Complex MeasureTheory Filter Finset Set
open scoped Topology
namespace GBLinnikMajorAnalyticInfinitePrincipal
open GBLinnikMajorAnalyticCompletedZeros
  GBLinnikMajorAnalyticRowsRepeated GBLinnikMajorAnalyticHadamardInputs
  GBLinnikMajorAnalyticPrincipalWindow GBLinnikMajorAnalyticWindow
  GBLinnikMajorAnalyticAmplitude GBLinnikMajorAnalyticWindowPacket
  GBLinnikMajorAnalyticWindowFrozen GBLinnikMajorAnalyticWindowLimit
  GBLinnikMajorAnalyticSpectralSummability GBLinnikMajorAnalyticPrincipalBudget
  GBLinnikMajorAnalyticXiRow XiZeros GBLinnikMajorAnalyticXiCore

private theorem xi_zero_countable : Countable NontrivialZero := by
  let Z : Set ℂ := {s | riemannXi s = 0}
  have h0 : riemannXi 0 ≠ 0 := xi_ne_zero_at_trivial_points.1
  have hA : AnalyticOnNhd ℂ riemannXi univ :=
    xi_entire.differentiableOn.analyticOnNhd isOpen_univ
  have hCo : Zᶜ ∈ codiscrete ℂ := hA.preimage_zero_mem_codiscrete h0
  have hDis := (compl_mem_codiscrete_iff.mp hCo).2
  have hCt := (HereditarilyLindelofSpace.isLindelof Z).countable_of_isDiscrete hDis
  let f : NontrivialZero → Z := fun z => ⟨z.val,(xi_zeros_are_nontrivial_zeros _).2 ⟨z,rfl⟩⟩
  have hInj : Function.Injective f := by
    intro z w he
    have hv := congrArg (fun u : Z => u.val) he
    change z.val=w.val at hv
    exact Subtype.ext hv
  let _ : Countable Z := hCt.to_subtype
  exact hInj.countable


/-- An infinite genuine principal unit window. The only remaining inputs are
uniformly checked scalar zero moments; convergence is proved from the analytic Hadamard row. -/
theorem infinite_principal (hGRH : rightNonvanishing)
    (ε : ℝ) (hε : |ε| ≤ 1) (c : RepeatedXi → ℂ) (hc : ∀ i, ‖c i‖ ≤ 1)
    {a : ℝ} (ha : 1 ≤ a) (M₀ M₁ : ℝ) (hM₁ : 0 ≤ M₁)
    (h0 : ∀ S : Finset (RepeatedXi), E₀ S a ≤ M₀)
    (h1 : ∀ S : Finset (RepeatedXi), ∀ v ∈ Ioc a (a+1),
      E₁ S v ≤ M₁ * Real.exp (v-(a+1))) :
    let μ := (volume : Measure ℝ).restrict (Ioc a (a+1))
    let F := fun x => ∑' i : RepeatedXi, c i * amp ε (ordinate i) x * phase (-ordinate i) x
    MemLp F 2 μ ∧ l2 μ (fun x => ‖F x‖) ≤
      Real.sqrt (Real.exp 1*M₀) +
      Real.sqrt (Real.exp 1*M₁) * (2*(1-Real.exp (-(1:ℝ)/2))) := by
  intro μ F
  letI : Countable NontrivialZero := xi_zero_countable
  letI : Countable RepeatedXi := inferInstanceAs
    (Countable (Σ s : NontrivialZero, Fin (analyticOrderNatAt riemannZeta s.val)))
  have hK : Summable (fun i : RepeatedXi => 4/(4+(ordinate i)^2)) := by
    have h := xi_row hGRH (σ:=5/2) (by norm_num) 0
    norm_num [GBLinnikMajorAnalyticGlobalRow.lorentz] at h
    have h' := repeat_hasSum (fun z : NontrivialZero => analyticOrderNatAt riemannZeta z.val)
      (fun z => 4/(4+(z.val.im)^2)) (fun _ => by positivity) h
    exact h'.summable
  let A := fun (i : RepeatedXi) (x : ℝ) => c i * amp ε (ordinate i) x * phase (-ordinate i) x
  let D := Real.sqrt (Real.exp 1*M₀) + Real.sqrt (Real.exp 1*M₁) * (2*(1-Real.exp (-(1:ℝ)/2)))
  have hE : Real.exp (-(1:ℝ)/2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hD : 0 ≤ D := by
    unfold D
    exact add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (by norm_num) (sub_nonneg.mpr hE)))
  apply limit_packet μ A D hD
  · have hm : ∀ᵐ x ∂μ, x ∈ Ioc a (a+1) := ae_restrict_mem measurableSet_Ioc
    filter_upwards [hm] with x hx
    exact packet_summable ordinate c hc hK hε
      (by have := (Set.mem_Ioc.mp hx).1; linarith)
  · intro S
    have haCont : Continuous (fun x : ℝ => ∑ i ∈ S, A i x) := by
      have ht : Continuous GBLinnikMajorAnalyticLogAngle.theta := by
        unfold GBLinnikMajorAnalyticLogAngle.theta
        fun_prop
      apply continuous_finsetSum
      intro i _
      unfold A amp phase
      fun_prop
    apply (memLp_two_iff_integrable_sq_norm haCont.aestronglyMeasurable).mpr
    exact ((haCont.norm.pow 2).intervalIntegrable a (a+1)).1
  · intro S
    exact principal_unit_window hGRH S ε hε c
      (fun i _ => hc i) ha M₀ M₁ hM₁ (h0 S) (h1 S)

end GBLinnikMajorAnalyticInfinitePrincipal

#print axioms GBLinnikMajorAnalyticInfinitePrincipal.infinite_principal
