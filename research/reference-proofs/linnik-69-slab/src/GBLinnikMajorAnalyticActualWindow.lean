import GBLinnikMajorAnalyticRowsRepeated
import GBLinnikMajorAnalyticWeightedMoment

open Complex MeasureTheory Finset Set
namespace GBLinnikMajorAnalyticActualWindow
open GBLinnikMajorAnalyticRowsRepeated
  GBLinnikMajorAnalyticCompletedZeros
  GBLinnikMajorAnalyticWindow GBLinnikMajorAnalyticWindowPacket
  GBLinnikMajorAnalyticAmplitude GBLinnikMajorAnalyticAmplitudeDecay

/-- Height of a zero slot, repeated exactly by analytic multiplicity. -/
noncomputable def ordinate {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (i : Repeated χ) : ℝ :=
  i.1.val.im

noncomputable def E₀ {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (S : Finset (Repeated χ)) (v : ℝ) : ℝ :=
  ∑ i ∈ S, rowBudget q (ordinate i) * (2*Real.pi*Real.exp (-2*|ordinate i| * Real.exp (-v)))

noncomputable def E₁ {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (S : Finset (Repeated χ)) (v : ℝ) : ℝ :=
  ∑ i ∈ S, rowBudget q (ordinate i) *
    ((2*Real.pi*Real.exp (-2*|ordinate i| * Real.exp (-v))) *
    ((269/250:ℝ)*Real.exp (-v)*|ordinate i|)^2)

/-- The actual nonprincipal finite main-arc unit window, with no generic row,
Gram, amplitude, or integrability hypotheses. Only scalar zero moments remain. -/
theorem nonprincipal_unit_window {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hp : χ.IsPrimitive) (hGRH : rightNonvanishing)
    (S : Finset (Repeated χ)) (ε : ℝ) (hε : |ε| ≤ 1)
    (c : Repeated χ → ℂ) (hc : ∀ i ∈ S, ‖c i‖ ≤ 1)
    {a : ℝ} (ha : 1 ≤ a) (M₀ M₁ : ℝ) (hM₁ : 0 ≤ M₁)
    (h0 : E₀ S a ≤ M₀)
    (h1 : ∀ v ∈ Ioc a (a+1), E₁ S v ≤ M₁ * Real.exp (v-(a+1))) :
    let μ := (volume : Measure ℝ).restrict (Ioc a (a+1))
    l2 μ (fun x => ‖packet S ε ordinate c x x‖) ≤
      Real.sqrt (Real.exp 1*M₀) +
      Real.sqrt (Real.exp 1*M₁) * (2*(1-Real.exp (-(1:ℝ)/2))) := by
  apply GBLinnikMajorAnalyticWeightedMoment.unit_window_two_moments_right
    S ε hε ordinate c ha (fun i => rowBudget q (ordinate i)) M₀ M₁ hM₁
  · intro i hi
    exact primitive_finite_budget χ hχ hp hGRH (ordinate i) S
  · apply le_trans _ h0
    unfold E₀
    apply sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (rowBudget_nonneg _)
    have h := mul_le_of_le_one_left (norm_nonneg (amp ε (ordinate i) a)) (hc i hi)
    rw [norm_mul]
    exact (pow_le_pow_left₀ (by positivity) h 2).trans (amp_sq_decay (by linarith) hε _)
  · intro v hv
    apply le_trans _ (h1 v hv)
    unfold E₁
    apply sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (rowBudget_nonneg _)
    have h := mul_le_of_le_one_left (norm_nonneg (ampD ε (ordinate i) v)) (hc i hi)
    rw [norm_mul]
    exact (pow_le_pow_left₀ (by positivity) h 2).trans
      (ampD_sq_decay (ha.trans (Set.mem_Ioc.mp hv).1.le) hε _)

end GBLinnikMajorAnalyticActualWindow
#print axioms GBLinnikMajorAnalyticActualWindow.nonprincipal_unit_window
