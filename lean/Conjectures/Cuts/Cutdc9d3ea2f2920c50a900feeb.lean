import Mathlib

-- child 1 zh: 指标模三为零的类
-- child 1 en: indices divisible by three
-- child 2 zh: 指标模三非零的类
-- child 2 en: indices not divisible by three

theorem Conjectures.Cuts.Cutdc9d3ea2f2920c50a900feeb
    (h₁ : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → (8 : ℕ) < x2 → 3 ∣ x2 → (0 : ℕ) < {x5 ∈ Finset.range ((2 : ℕ) * x2 ^ (6 : ℕ) + (1 : ℕ)) | Nat.Prime x5 ∧ Nat.Prime ((2 : ℕ) * x2 ^ (6 : ℕ) - x5)}.card)
    (h₂ : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → (8 : ℕ) < x2 → ¬ 3 ∣ x2 → (0 : ℕ) < {x5 ∈ Finset.range ((2 : ℕ) * x2 ^ (6 : ℕ) + (1 : ℕ)) | Nat.Prime x5 ∧ Nat.Prime ((2 : ℕ) * x2 ^ (6 : ℕ) - x5)}.card) :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → (8 : ℕ) < x2 → (0 : ℕ) < {x5 ∈ Finset.range ((2 : ℕ) * x2 ^ (6 : ℕ) + (1 : ℕ)) | Nat.Prime x5 ∧ Nat.Prime ((2 : ℕ) * x2 ^ (6 : ℕ) - x5)}.card) := by
  obtain ⟨N₁, h₁⟩ := h₁
  obtain ⟨N₂, h₂⟩ := h₂
  refine ⟨max N₁ N₂, ?_⟩
  intro x hx h8
  by_cases h : 3 ∣ x
  · exact h₁ x (le_trans (le_max_left N₁ N₂) hx) h8 h
  · exact h₂ x (le_trans (le_max_right N₁ N₂) hx) h8 h
