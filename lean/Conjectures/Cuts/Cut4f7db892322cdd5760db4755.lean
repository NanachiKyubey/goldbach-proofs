import Mathlib

-- child 1 zh: 偶数 x3 上，按窗口长度 x4 的奇偶拆分：x4 为偶数时，区间 Ico x3 (x3+x4) 内满足条件的奇数个数不少于 13*x4/100。
-- child 1 en: For even x3 and even window length x4, the qualifying odd numbers in Ico x3 (x3+x4) number at least 13*x4/100.
-- child 2 zh: 窗口长度 x4 为奇数时的同一结论。
-- child 2 en: The same conclusion when the window length x4 is odd.

theorem Conjectures.Cuts.Cut4f7db892322cdd5760db4755
  (h₁ : have x1 : ℕ → ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x1) | Nat.Prime (x1 - (2 : ℕ) ^ x2)}.card; ∃ (x2 : ℕ), ∀ (x3 x4 : ℕ), x2 ≤ x3 → x3 % (2 : ℕ) = (0 : ℕ) → x4 % (2 : ℕ) = (0 : ℕ) → x3 ≤ x4 ^ (2 : ℕ) → x4 ≤ x3 → (13 : ℕ) * x4 ≤ (100 : ℕ) * {x9 ∈ Finset.Ico x3 (x3 + x4) | Odd x9 ∧ (0 : ℕ) < x1 x9}.card)
  (h₂ : have x1 : ℕ → ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x1) | Nat.Prime (x1 - (2 : ℕ) ^ x2)}.card; ∃ (x2 : ℕ), ∀ (x3 x4 : ℕ), x2 ≤ x3 → x3 % (2 : ℕ) = (0 : ℕ) → x4 % (2 : ℕ) ≠ (0 : ℕ) → x3 ≤ x4 ^ (2 : ℕ) → x4 ≤ x3 → (13 : ℕ) * x4 ≤ (100 : ℕ) * {x9 ∈ Finset.Ico x3 (x3 + x4) | Odd x9 ∧ (0 : ℕ) < x1 x9}.card) :
  have x1 : ℕ → ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x1) | Nat.Prime (x1 - (2 : ℕ) ^ x2)}.card; ∃ (x2 : ℕ), ∀ (x3 x4 : ℕ), x2 ≤ x3 → x3 % (2 : ℕ) = (0 : ℕ) → x3 ≤ x4 ^ (2 : ℕ) → x4 ≤ x3 → (13 : ℕ) * x4 ≤ (100 : ℕ) * {x9 ∈ Finset.Ico x3 (x3 + x4) | Odd x9 ∧ (0 : ℕ) < x1 x9}.card := by
  classical
  dsimp only at h₁ h₂ ⊢
  obtain ⟨N₁, h₁'⟩ := h₁
  obtain ⟨N₂, h₂'⟩ := h₂
  refine ⟨max N₁ N₂, ?_⟩
  intro x3 x4 hx3 hev hsq hle
  by_cases h : x4 % (2 : ℕ) = (0 : ℕ)
  · exact h₁' x3 x4 (le_trans (le_max_left N₁ N₂) hx3) hev h hsq hle
  · exact h₂' x3 x4 (le_trans (le_max_right N₁ N₂) hx3) hev h hsq hle
