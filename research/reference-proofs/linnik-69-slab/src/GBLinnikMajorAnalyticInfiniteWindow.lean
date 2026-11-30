import GBLinnikMajorAnalyticSpectralSummability

open Complex MeasureTheory Filter Finset Set
namespace GBLinnikMajorAnalyticInfiniteWindow
open GBLinnikMajorAnalyticCompletedZeros
  GBLinnikMajorAnalyticRowsRepeated GBLinnikMajorAnalyticHadamardInputs
  GBLinnikMajorAnalyticActualWindow GBLinnikMajorAnalyticWindow
  GBLinnikMajorAnalyticAmplitude GBLinnikMajorAnalyticWindowPacket
  GBLinnikMajorAnalyticWindowFrozen GBLinnikMajorAnalyticWindowLimit
  GBLinnikMajorAnalyticSpectralSummability

/-- An infinite genuine nonprincipal unit window. The only remaining inputs are
uniformly checked scalar zero moments; convergence is proved from the analytic Hadamard row. -/
theorem infinite_nonprincipal {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hp : χ.IsPrimitive) (hGRH : rightNonvanishing)
    (ε : ℝ) (hε : |ε| ≤ 1) (c : Repeated χ → ℂ) (hc : ∀ i, ‖c i‖ ≤ 1)
    {a : ℝ} (ha : 1 ≤ a) (M₀ M₁ : ℝ) (hM₁ : 0 ≤ M₁)
    (h0 : ∀ S : Finset (Repeated χ), E₀ S a ≤ M₀)
    (h1 : ∀ S : Finset (Repeated χ), ∀ v ∈ Ioc a (a+1),
      E₁ S v ≤ M₁ * Real.exp (v-(a+1))) :
    let μ := (volume : Measure ℝ).restrict (Ioc a (a+1))
    let F := fun x => ∑' i : Repeated χ, c i * amp ε (ordinate i) x * phase (-ordinate i) x
    MemLp F 2 μ ∧ l2 μ (fun x => ‖F x‖) ≤
      Real.sqrt (Real.exp 1*M₀) +
      Real.sqrt (Real.exp 1*M₁) * (2*(1-Real.exp (-(1:ℝ)/2))) := by
  intro μ F
  letI : Countable (zeros χ) := zeros_countable χ hχ hp hGRH
  letI : Countable (Repeated χ) := inferInstanceAs
    (Countable (Σ s : zeros χ, Fin (multiplicity χ s)))
  let A := fun (i : Repeated χ) (x : ℝ) => c i * amp ε (ordinate i) x * phase (-ordinate i) x
  let D := Real.sqrt (Real.exp 1*M₀) + Real.sqrt (Real.exp 1*M₁) * (2*(1-Real.exp (-(1:ℝ)/2)))
  have hE : Real.exp (-(1:ℝ)/2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hD : 0 ≤ D := by
    unfold D
    exact add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (by norm_num) (sub_nonneg.mpr hE)))
  apply limit_packet μ A D hD
  · have hm : ∀ᵐ x ∂μ, x ∈ Ioc a (a+1) := ae_restrict_mem measurableSet_Ioc
    filter_upwards [hm] with x hx
    exact primitive_zero_packet_summable χ hχ hp hGRH c hc hε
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
    exact nonprincipal_unit_window χ hχ hp hGRH S ε hε c
      (fun i _ => hc i) ha M₀ M₁ hM₁ (h0 S) (h1 S)

end GBLinnikMajorAnalyticInfiniteWindow

#print axioms GBLinnikMajorAnalyticInfiniteWindow.infinite_nonprincipal
