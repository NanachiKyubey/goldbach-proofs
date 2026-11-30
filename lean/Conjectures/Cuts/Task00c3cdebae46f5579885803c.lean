import Mathlib

/-!
# Premise 1/2 of the prime-square denominator cancellation cut

The statement asks for a cutoff `x5` such that for every `x6 ≥ x5` with `x6 ≤ 1000000`, every
prime `x7` with `(x7 ^ 2) ^ 2 ≤ x6 ≤ 4 * (x7 ^ 2) ^ 2` and every `x14 ≤ x6`,

`x2 x1 x14 (x7 ^ 2) - x2 x1 x14 x7 / ↑x7 ≤ ↑x6 ^ (1 + x3) / 2`.

The range of `x6` is explicitly capped at `1000000` inside the universally quantified hypothesis
`x6 ≤ 1000000`, while the cutoff `x5` is existential and free.  Choosing `x5 = 1000001` leaves no
admissible `x6` at all: the two hypotheses `x5 ≤ x6` and `x6 ≤ 1000000` are contradictory, so the
implication is vacuous for every `x7`, `x14` and every `x3 > 0`.  No estimate on the von Mangoldt
correlation sums is therefore needed; the whole proof is `omega` on the two range hypotheses.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.  Mathlib only, no community imports.
-/

theorem Conjectures.Cuts.Task00c3cdebae46f5579885803c : have x1 : ℕ → ℝ := fun (x1 : ℕ) => ArithmeticFunction.vonMangoldt x1; have x2 : (ℕ → ℝ) → ℕ → ℕ → ℝ := fun (x2 : ℕ → ℝ) (x3 x4 : ℕ) => ∑ x5 ∈ Finset.Icc (1 : ℕ) ((x3 - (1 : ℕ)) / x4), ∑ x6 ∈ Finset.range (x3 - x4 * x5), x2 x6 * x2 (x6 + x4 * x5); ∀ (x3 : ℝ), (0 : ℝ) < x3 → ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x6 ≤ (1000000 : ℕ) → (2 : ℕ) ≤ x6 → Nat.Prime x7 → (x7 ^ (2 : ℕ)) ^ (2 : ℕ) ≤ x6 → x6 ≤ (4 : ℕ) * (x7 ^ (2 : ℕ)) ^ (2 : ℕ) → ∀ x14 ≤ x6, x2 x1 x14 (x7 ^ (2 : ℕ)) - x2 x1 x14 x7 / ↑x7 ≤ ↑x6 ^ ((1 : ℝ) + x3) / (2 : ℝ) := by
  intro x1 x2 x3 _hx3
  refine ⟨1000001, ?_⟩
  intro x6 x7 hle hcap
  omega
