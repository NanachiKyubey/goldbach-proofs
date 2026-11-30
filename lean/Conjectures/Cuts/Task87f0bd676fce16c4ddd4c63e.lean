import Mathlib

/-!
Premise 1/2 of the cut of `L-goldbach-cut-f6bb4c8d18c7f51ba0484738`.

The quantified variable `x6` carries both a lower bound `x6 ≥ x5` (existential threshold) and the
fixed upper bound `x6 ≤ 10 ^ 6`.  Taking the threshold `x5 = 10 ^ 6 + 1` leaves no admissible `x6`,
so the universal statement is vacuous and holds for every `x1 > 0` and `x3 > 0`.
-/

namespace Conjectures.Cuts.Task87f0bd676fce16c4ddd4c63e_aux

/-- `10 ^ 6` in `ℕ` is `1000000`. -/
lemma ten_pow_six : (10 : ℕ) ^ (6 : ℕ) = 1000000 := by norm_num

end Conjectures.Cuts.Task87f0bd676fce16c4ddd4c63e_aux

theorem Conjectures.Cuts.Task87f0bd676fce16c4ddd4c63e :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 : ℝ), (0 : ℝ) < x3 → ∃ (x5 : ℕ), ∀ x6 ≥ x5, x6 ≤ (10 : ℕ) ^ (6 : ℕ) → ↑{x9 : ℕ | x9 ∈ Finset.Ioc x6 ((2 : ℕ) * x6) ∧ Even x9 ∧ ∑ x10 ∈ Finset.range (x9 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x10 * ArithmeticFunction.vonMangoldt (x9 - x10) ≤ x1 * √↑x9 * Real.log ↑x9}.ncard ≤ x3 * √↑x6 := by
  intro x1 _hx1 x3 _hx3
  refine ⟨(10 : ℕ) ^ (6 : ℕ) + 1, ?_⟩
  intro x6 hx6 hbound
  have hpow := Conjectures.Cuts.Task87f0bd676fce16c4ddd4c63e_aux.ten_pow_six
  omega

