import Mathlib

-- child 1 zh: 偶数上界 x2 再按模 4 细分：x2 是 4 的倍数时，2*x2^6 的哥德巴赫表示个数为正。
-- child 1 en: For even x2 that is a multiple of 4, the count of Goldbach representations of 2*x2^6 is positive.
-- child 2 zh: 偶数上界 x2 不是 4 的倍数（除以 4 余 2）时的同一结论。
-- child 2 en: The same conclusion when the even x2 is not a multiple of 4.

theorem Conjectures.Cuts.Cut905e80dfc61f14e32f717cc2
  (h₁ : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → x2 % (2 : ℕ) = (0 : ℕ) → x2 % (4 : ℕ) = (0 : ℕ) → (0 : ℕ) < {x5 ∈ Finset.range ((2 : ℕ) * x2 ^ (6 : ℕ) + (1 : ℕ)) | Nat.Prime x5 ∧ Nat.Prime ((2 : ℕ) * x2 ^ (6 : ℕ) - x5)}.card)
  (h₂ : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → x2 % (2 : ℕ) = (0 : ℕ) → x2 % (4 : ℕ) ≠ (0 : ℕ) → (0 : ℕ) < {x5 ∈ Finset.range ((2 : ℕ) * x2 ^ (6 : ℕ) + (1 : ℕ)) | Nat.Prime x5 ∧ Nat.Prime ((2 : ℕ) * x2 ^ (6 : ℕ) - x5)}.card) :
  ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → x2 % (2 : ℕ) = (0 : ℕ) → (0 : ℕ) < {x5 ∈ Finset.range ((2 : ℕ) * x2 ^ (6 : ℕ) + (1 : ℕ)) | Nat.Prime x5 ∧ Nat.Prime ((2 : ℕ) * x2 ^ (6 : ℕ) - x5)}.card := by
  obtain ⟨N₁, h₁'⟩ := h₁
  obtain ⟨N₂, h₂'⟩ := h₂
  refine ⟨max N₁ N₂, ?_⟩
  intro x2 hx2 hev
  by_cases h : x2 % (4 : ℕ) = (0 : ℕ)
  · exact h₁' x2 (le_trans (le_max_left N₁ N₂) hx2) hev h
  · exact h₂' x2 (le_trans (le_max_right N₁ N₂) hx2) hev h
