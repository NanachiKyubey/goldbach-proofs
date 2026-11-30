import Mathlib

/-!
Adapted from the fleet proof of the sibling cut `L-goldbach-cut-0823cd5c4aa18546cf1e84a5`
(the same statement with the range written as `(10 : ℕ) ^ 12`).

The inner quantifier is guarded by `x3 ≤ x4` and `x4 ≤ 1000000000000`, so the witness
`x3 = 1000000000001` makes the two guards contradictory and the universal statement
vacuous; `x2 = 1` satisfies `0 < x2`.
-/

theorem Conjectures.Cuts.Task11e01abac9066456c4e66a67 :
    have x1 : ℕ → ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x1) | Nat.Prime (x1 - (2 : ℕ) ^ x2)}.card; ∃ (x2 : ℕ), (0 : ℕ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), x3 ≤ x4 → x4 ≤ (1000000000000 : ℕ) → x4 ≤ x5 ^ (2 : ℕ) → x5 ≤ x4 → Odd x4 → x5 ≤ x2 * {x11 ∈ Finset.Ico x4 (x4 + x5) | Odd x11 ∧ x1 x11 = (1 : ℕ)}.card ∧ (0 : ℕ) ≤ x4 := by
  have x1 : ℕ → ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x1) | Nat.Prime (x1 - (2 : ℕ) ^ x2)}.card
  refine ⟨1, by omega, 1000000000001, ?_⟩
  intro x4 x5 h1 h2
  omega
