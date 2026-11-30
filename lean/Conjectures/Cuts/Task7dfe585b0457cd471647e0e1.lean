import Mathlib

/-!
# Premise 1/2 of the cut of L-goldbach-cut-c7e4f3fa4fea0ff659ed2a10

The quantified statement carries its own upper cutoff on the main variable: the hypotheses are
`x4 ≥ x3` together with `x4 ≤ 10 ^ 12`.  Taking the existential cutoff `x3 = 10 ^ 12 + 1`
leaves no admissible `x4`, so every conclusion is vacuous and no estimate on von Mangoldt
exponential sums is needed.  The positivity hypothesis on `x1` and the frequency `x8`, the
length `x9` and the bound `x4 ^ x1 * (x4 / √(x8.den) + √(x4 * x8.den))` are never used.
-/

theorem Conjectures.Cuts.Task7dfe585b0457cd471647e0e1 :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ x4 ≥ x3, x4 ≤ (10 : ℕ) ^ (12 : ℕ) → (2 : ℕ) ≤ x4 → ∀ (x8 : ℚ), ∀ x9 ≤ x4, ‖∑ x11 ∈ Finset.range x9, ↑(ArithmeticFunction.vonMangoldt x11) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x11 * ↑x8) * Complex.I)‖ ≤ ↑x4 ^ x1 * (↑x4 / √↑x8.den + √(↑x4 * ↑x8.den)) := by
  intro x1 _
  refine ⟨(10 : ℕ) ^ (12 : ℕ) + 1, ?_⟩
  intro x4 hx4 hle
  omega
