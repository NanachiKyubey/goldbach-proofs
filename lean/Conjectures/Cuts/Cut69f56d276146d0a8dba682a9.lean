import Mathlib

-- child 1 zh: 上界 x2 为偶数时，区间内的哥德巴赫表示个数为正。
-- child 1 en: For even x2, the number of Goldbach representations in the range is positive.
-- child 2 zh: 上界 x2 为奇数时的同一结论。
-- child 2 en: The same conclusion for odd x2.

theorem Conjectures.Cuts.Cut69f56d276146d0a8dba682a9
  (h₁ : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → x2 % 2 = 0 → (0 : ℕ) < {x4 ∈ Finset.range ((2 : ℕ) * x2 ^ (6 : ℕ) + (1 : ℕ)) | Nat.Prime x4 ∧ Nat.Prime ((2 : ℕ) * x2 ^ (6 : ℕ) - x4)}.card)
  (h₂ : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → x2 % 2 = 1 → (0 : ℕ) < {x4 ∈ Finset.range ((2 : ℕ) * x2 ^ (6 : ℕ) + (1 : ℕ)) | Nat.Prime x4 ∧ Nat.Prime ((2 : ℕ) * x2 ^ (6 : ℕ) - x4)}.card) :
  ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → (0 : ℕ) < {x4 ∈ Finset.range ((2 : ℕ) * x2 ^ (6 : ℕ) + (1 : ℕ)) | Nat.Prime x4 ∧ Nat.Prime ((2 : ℕ) * x2 ^ (6 : ℕ) - x4)}.card := by
  obtain ⟨N₁, h₁'⟩ := h₁
  obtain ⟨N₂, h₂'⟩ := h₂
  refine ⟨max N₁ N₂, ?_⟩
  intro x2 hx2
  have hx1 : N₁ ≤ x2 := le_trans (le_max_left N₁ N₂) hx2
  have hx2' : N₂ ≤ x2 := le_trans (le_max_right N₁ N₂) hx2
  by_cases h : x2 % 2 = 0
  · exact h₁' x2 hx1 h
  · have hodd : x2 % 2 = 1 := by omega
    exact h₂' x2 hx2' hodd
