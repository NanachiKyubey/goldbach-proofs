import GBLinnikMajorAnalyticHadamardInputs
import Hadamard.OrderOne.OrderFromMaxModulus

open Complex Filter
namespace GBLinnikMajorAnalyticHadamardOrder
open GBLinnikMajorAnalyticCompletedZeros.Primitive
  GBLinnikMajorAnalyticHadamardInputs Hadamard

theorem completion_hasFiniteOrder {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hp : χ.IsPrimitive) : hasFiniteOrder (completion χ) := by
  have h := order_eventual χ hχ hp (ε:=1) zero_lt_one
  obtain ⟨R,hR⟩ := eventually_atTop.mp h
  exact ⟨completion_differentiable χ hχ, 1+1, R, fun z hz => hR ‖z‖ hz z rfl⟩

theorem completion_order_le_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hp : χ.IsPrimitive) : order (completion χ) ≤ 1 := by
  apply order_le_one_of_forall_pos_eventually_maxModulus_le_exp_rpow_one_add
    _ (completion_differentiable χ hχ)
  intro ε hε
  filter_upwards [eventually_ge_atTop (0:ℝ),order_eventual χ hχ hp hε] with r hr h
  exact maxModulus_le_of_forall_norm_le _ (completion_differentiable χ hχ).continuous hr
    (fun z hz => (h z hz).le)

end GBLinnikMajorAnalyticHadamardOrder
#print axioms GBLinnikMajorAnalyticHadamardOrder.completion_order_le_one
