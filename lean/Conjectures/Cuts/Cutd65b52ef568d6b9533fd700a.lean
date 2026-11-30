import Mathlib

-- child 1 zh: 中等尺度段 10^12 < x ≤ 10^14 上，素数幂表示数超过平凡计数上界。
-- child 1 en: On the middle range 10^12 < x <= 10^14 the prime-power representations exceed the trivial count.
-- child 2 zh: 大尺度段 x > 10^14 上，同一超越关系成立。
-- child 2 en: On the large range x > 10^14 the same excess relation holds.
theorem Conjectures.Cuts.Cutd65b52ef568d6b9533fd700a
    (h₁ : ∃ (x1 : ℕ), ∀ x2 ≥ x1, (10 : ℕ) ^ (12 : ℕ) < x2 → x2 ≤ (10 : ℕ) ^ (14 : ℕ) → (have x5 : ℕ := (2 : ℕ) * x2 ^ (6 : ℕ); (2 : ℕ) * x5.sqrt * Nat.log (2 : ℕ) x5 < {x6 ∈ Finset.range (x5 + (1 : ℕ)) | IsPrimePow x6 ∧ IsPrimePow (x5 - x6)}.card))
    (h₂ : ∃ (x1 : ℕ), ∀ x2 ≥ x1, (10 : ℕ) ^ (14 : ℕ) < x2 → (have x5 : ℕ := (2 : ℕ) * x2 ^ (6 : ℕ); (2 : ℕ) * x5.sqrt * Nat.log (2 : ℕ) x5 < {x6 ∈ Finset.range (x5 + (1 : ℕ)) | IsPrimePow x6 ∧ IsPrimePow (x5 - x6)}.card))
    : (∃ (x1 : ℕ), ∀ x2 ≥ x1, (10 : ℕ) ^ (12 : ℕ) < x2 → (have x5 : ℕ := (2 : ℕ) * x2 ^ (6 : ℕ); (2 : ℕ) * x5.sqrt * Nat.log (2 : ℕ) x5 < {x6 ∈ Finset.range (x5 + (1 : ℕ)) | IsPrimePow x6 ∧ IsPrimePow (x5 - x6)}.card)) := by
  obtain ⟨N₁, h₁⟩ := h₁
  obtain ⟨N₂, h₂⟩ := h₂
  refine ⟨max N₁ N₂, ?_⟩
  intro x2 hx hgt
  by_cases hcut : x2 ≤ (10 : ℕ) ^ (14 : ℕ)
  · exact h₁ x2 (le_trans (le_max_left _ _) hx) hgt hcut
  · exact h₂ x2 (le_trans (le_max_right _ _) hx) (lt_of_not_ge hcut)
