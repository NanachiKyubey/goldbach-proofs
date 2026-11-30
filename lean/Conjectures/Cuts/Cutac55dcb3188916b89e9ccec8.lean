import Mathlib

-- child 1 zh: 奇数上界 x2 再按模 4 细分：x2 除以 4 余 1 时，2*x2^6 的哥德巴赫表示个数为正。
-- child 1 en: For odd x2 congruent to 1 modulo 4, the count of Goldbach representations of 2*x2^6 is positive.
-- child 2 zh: 奇数上界 x2 除以 4 余 3 时的同一结论。
-- child 2 en: The same conclusion for odd x2 congruent to 3 modulo 4.

theorem Conjectures.Cuts.Cutac55dcb3188916b89e9ccec8
  (h₁ : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → x2 % (2 : ℕ) = (1 : ℕ) → x2 % (4 : ℕ) = (1 : ℕ) → (0 : ℕ) < {x5 ∈ Finset.range ((2 : ℕ) * x2 ^ (6 : ℕ) + (1 : ℕ)) | Nat.Prime x5 ∧ Nat.Prime ((2 : ℕ) * x2 ^ (6 : ℕ) - x5)}.card)
  (h₂ : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → x2 % (2 : ℕ) = (1 : ℕ) → x2 % (4 : ℕ) ≠ (1 : ℕ) → (0 : ℕ) < {x5 ∈ Finset.range ((2 : ℕ) * x2 ^ (6 : ℕ) + (1 : ℕ)) | Nat.Prime x5 ∧ Nat.Prime ((2 : ℕ) * x2 ^ (6 : ℕ) - x5)}.card) :
  ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → x2 % (2 : ℕ) = (1 : ℕ) → (0 : ℕ) < {x5 ∈ Finset.range ((2 : ℕ) * x2 ^ (6 : ℕ) + (1 : ℕ)) | Nat.Prime x5 ∧ Nat.Prime ((2 : ℕ) * x2 ^ (6 : ℕ) - x5)}.card := by
  obtain ⟨N₁, h₁'⟩ := h₁
  obtain ⟨N₂, h₂'⟩ := h₂
  refine ⟨max N₁ N₂, ?_⟩
  intro x2 hx2 hev
  by_cases h : x2 % (4 : ℕ) = (1 : ℕ)
  · exact h₁' x2 (le_trans (le_max_left N₁ N₂) hx2) hev h
  · exact h₂' x2 (le_trans (le_max_right N₁ N₂) hx2) hev h
