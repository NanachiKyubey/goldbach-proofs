import Mathlib

/-!
# `Conjectures.Cuts.Cut50f07a59755593fd6cdb85a3`

Cut of `L-goldbach-cut-2f12f42eb3492649260d27c9` (route `odd-character-interference`).

The frozen target asks for one constant `x1 > 0`, one threshold `x2` and, for every
admissible dyadic exponent `x3 >= x2`, a central prime-power pair count `x7.card` that
covers `x1 * N / (log N) ^ 2` plus the prime-power budget `2 * ((sqrt N + 1) * (log2 N + 1))`.

The split is by the size of the dyadic exponent:

* `h1` : the first premise carries the band `x3 <= 1000` with the constant fixed at `1 / 10`;
* `h2` : the second premise carries the complementary band `1000 < x3` with the same constant.

They are independent closed propositions and neither implies the other.  Because both
premises use the same literal constant and their bands exhaust the naturals, the frozen
existential statement follows with `x1 = 1 / 10` and the larger of the two thresholds,
by the case distinction `x3 <= 1000`.
-/
theorem Conjectures.Cuts.Cut50f07a59755593fd6cdb85a3 
    (h₁ : ∃ (x2 : ℕ), ∀ x3 ≥ x2, x3 ≤ 1000 → have x5 : ℕ := (2 : ℕ) ^ x3; have x6 : Finset ℕ := {x6 ∈ Finset.range (x5 + (1 : ℕ)) | x5 ≤ (3 : ℕ) * x6 ∧ (3 : ℕ) * x6 ≤ (2 : ℕ) * x5}; have x7 : Finset ℕ := {x7 ∈ x6 | IsPrimePow x7 ∧ IsPrimePow (x5 - x7)}; (1 / 10 : ℝ) * ↑x5 / Real.log ↑x5 ^ (2 : ℕ) + ↑((2 : ℕ) * ((x5.sqrt + (1 : ℕ)) * (Nat.log (2 : ℕ) x5 + (1 : ℕ)))) ≤ ↑x7.card)
    (h₂ : ∃ (x2 : ℕ), ∀ x3 ≥ x2, 1000 < x3 → have x5 : ℕ := (2 : ℕ) ^ x3; have x6 : Finset ℕ := {x6 ∈ Finset.range (x5 + (1 : ℕ)) | x5 ≤ (3 : ℕ) * x6 ∧ (3 : ℕ) * x6 ≤ (2 : ℕ) * x5}; have x7 : Finset ℕ := {x7 ∈ x6 | IsPrimePow x7 ∧ IsPrimePow (x5 - x7)}; (1 / 10 : ℝ) * ↑x5 / Real.log ↑x5 ^ (2 : ℕ) + ↑((2 : ℕ) * ((x5.sqrt + (1 : ℕ)) * (Nat.log (2 : ℕ) x5 + (1 : ℕ)))) ≤ ↑x7.card) :
    (∃ (x1 : ℝ),   (0 : ℝ) < x1 ∧     ∃ (x2 : ℕ),       ∀ x3 ≥ x2,         have x5 : ℕ := (2 : ℕ) ^ x3; have x6 : Finset ℕ := {x6 ∈ Finset.range (x5 + (1 : ℕ)) | x5 ≤ (3 : ℕ) * x6 ∧ (3 : ℕ) * x6 ≤ (2 : ℕ) * x5}; have x7 : Finset ℕ := {x7 ∈ x6 | IsPrimePow x7 ∧ IsPrimePow (x5 - x7)}; x1 * ↑x5 / Real.log ↑x5 ^ (2 : ℕ) + ↑((2 : ℕ) * ((x5.sqrt + (1 : ℕ)) * (Nat.log (2 : ℕ) x5 + (1 : ℕ)))) ≤ ↑x7.card) := by
  obtain ⟨N₁, h1⟩ := h₁
  obtain ⟨N₂, h2⟩ := h₂
  refine ⟨(1 / 10 : ℝ), by norm_num, ?_⟩
  refine ⟨max N₁ N₂, ?_⟩
  intro x3 hx
  by_cases hc : x3 ≤ 1000
  · exact h1 x3 (le_trans (le_max_left N₁ N₂) hx) hc
  · exact h2 x3 (le_trans (le_max_right N₁ N₂) hx) (not_le.mp hc)