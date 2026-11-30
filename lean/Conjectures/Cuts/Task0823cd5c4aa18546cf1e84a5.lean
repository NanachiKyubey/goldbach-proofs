import Mathlib

theorem Conjectures.Cuts.Task0823cd5c4aa18546cf1e84a5 :
    have x1 : ℕ → ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x1) | Nat.Prime (x1 - (2 : ℕ) ^ x2)}.card; ∃ (x2 : ℕ), (0 : ℕ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), x3 ≤ x4 → x4 ≤ (10 : ℕ) ^ (12 : ℕ) → x4 ≤ x5 ^ (2 : ℕ) → x5 ≤ x4 → Odd x4 → x5 ≤ x2 * {x11 ∈ Finset.Ico x4 (x4 + x5) | Odd x11 ∧ x1 x11 = (1 : ℕ)}.card ∧ (0 : ℕ) ≤ x4 := by
  have x1 : ℕ → ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x1) | Nat.Prime (x1 - (2 : ℕ) ^ x2)}.card
  refine ⟨1, by omega, (10 : ℕ) ^ 12 + 1, ?_⟩
  intro x4 x5 h1 h2
  have hp : (10 : ℕ) ^ 12 = 1000000000000 := by norm_num
  omega
