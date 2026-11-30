import Mathlib

theorem Conjectures.Cuts.Task830798f6347018537dedc329 : (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ x3 ≥ Max.max x2 (3 : ℕ), x3 ≤ (1000000 : ℕ) → ∀ x6 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x3 / (2 : ℕ) / (2 : ℕ)), ∀ x8 ∈ Finset.Icc (Nat.log (2 : ℕ) x3 / (2 : ℕ) / (2 : ℕ) + (1 : ℕ)) (Nat.log (2 : ℕ) x3 / (2 : ℕ)), x1 * ↑x3 / Real.log ↑x3 ^ (2 : ℕ) ≤ ↑{x10 ∈ Finset.Ico x3 ((2 : ℕ) * x3) | Nat.Prime (x10 - (2 : ℕ) ^ x6) ∧ Nat.Prime (x10 - (2 : ℕ) ^ x8)}.card) := by
  refine ⟨1, by norm_num, 1000001, ?_⟩
  intro n hlo hhi
  omega
