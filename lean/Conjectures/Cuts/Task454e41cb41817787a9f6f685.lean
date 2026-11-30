import Mathlib

theorem Conjectures.Cuts.Task454e41cb41817787a9f6f685 : (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.filter Nat.Prime (Finset.Ioc x1 ((2 : ℕ) * x1)); have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => {x3 ∈ Finset.range ((2 : ℕ) * x2) | x3 ^ (2 : ℕ) + (1 : ℕ) < (2 : ℕ) * x2}; ∀ (x3 : ℕ), (∑ x4 ∈ x1 x3, ∑ x5 ∈ x2 x3, if x5 ^ (2 : ℕ) + (1 : ℕ) = x4 then (1 : ℝ) else (0 : ℝ)) = ↑{x4 ∈ x2 x3 | x4 ^ (2 : ℕ) + (1 : ℕ) ∈ x1 x3}.card) := by
  intro P Q X
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_ite_eq]
  rw [Finset.card_filter]
  push_cast
  rfl
