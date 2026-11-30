import Mathlib

-- child 1 en: Unconditional Goldbach exception bound on the upper half of palindromic digit boxes of bounded width k <= 2.
-- child 1 zh: 在字宽不超过 2 的回文数字盒上半部分上，证明哥猜例外个数的无条件控制上界。
-- child 2 en: Intrinsic power saving on the upper half of palindromic digit boxes of width k >= 3.
-- child 2 zh: 在字宽不小于 3 的回文数字盒上半部分上，证明哥猜例外个数的内在幂节省上界。

theorem Conjectures.Cuts.Cutdeba2162522cd7633be6f361
    (h_small_k : ∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∀ x3 ⊆ Finset.range x1, (2 : ℕ) ≤ x3.card → ∃ (x7 : ℝ), (0 : ℝ) < x7 ∧ ∀ (x8 : ℕ), x8 ≤ (2 : ℕ) → ∀ (x6 : ℝ), (0 : ℝ) < x6 → x6 < (1 : ℝ) → (↑{x9 ∈ {x9 ∈ Finset.Ico (x1 ^ x8 / (2 : ℕ)) (x1 ^ x8) | ∀ x10 < x8, HMod.hMod (x9 / x1 ^ x10) x1 ∈ x3 ∧ HMod.hMod (x9 / x1 ^ x10) x1 = HMod.hMod (x9 / x1 ^ (x8 - (1 : ℕ) - x10)) x1} | Even x9 ∧ ¬∃ x10 ∈ Finset.range (x9 + (1 : ℕ)), Nat.Prime x10 ∧ Nat.Prime (x9 - x10)}.card : ℝ) ≤ x7 * ((1 : ℝ) + ↑{x9 ∈ Finset.Ico (x1 ^ x8 / (2 : ℕ)) (x1 ^ x8) | ∀ x10 < x8, HMod.hMod (x9 / x1 ^ x10) x1 ∈ x3 ∧ HMod.hMod (x9 / x1 ^ x10) x1 = HMod.hMod (x9 / x1 ^ (x8 - (1 : ℕ) - x10)) x1}.card) ^ ((1 : ℝ) - x6))
    (h_large_k : ∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∀ x3 ⊆ Finset.range x1, (2 : ℕ) ≤ x3.card → ∃ (x6 : ℝ) (x7 : ℝ), (0 : ℝ) < x6 ∧ x6 < (1 : ℝ) ∧ (0 : ℝ) < x7 ∧ ∀ (x8 : ℕ), (3 : ℕ) ≤ x8 → (↑{x9 ∈ {x9 ∈ Finset.Ico (x1 ^ x8 / (2 : ℕ)) (x1 ^ x8) | ∀ x10 < x8, HMod.hMod (x9 / x1 ^ x10) x1 ∈ x3 ∧ HMod.hMod (x9 / x1 ^ x10) x1 = HMod.hMod (x9 / x1 ^ (x8 - (1 : ℕ) - x10)) x1} | Even x9 ∧ ¬∃ x10 ∈ Finset.range (x9 + (1 : ℕ)), Nat.Prime x10 ∧ Nat.Prime (x9 - x10)}.card : ℝ) ≤ x7 * ((1 : ℝ) + ↑{x9 ∈ Finset.Ico (x1 ^ x8 / (2 : ℕ)) (x1 ^ x8) | ∀ x10 < x8, HMod.hMod (x9 / x1 ^ x10) x1 ∈ x3 ∧ HMod.hMod (x9 / x1 ^ x10) x1 = HMod.hMod (x9 / x1 ^ (x8 - (1 : ℕ) - x10)) x1}.card) ^ ((1 : ℝ) - x6)) :
    (∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∀ x3 ⊆ Finset.range x1, (2 : ℕ) ≤ x3.card → ∃ (x6 : ℝ) (x7 : ℝ), (0 : ℝ) < x6 ∧ x6 < (1 : ℝ) ∧ (0 : ℝ) < x7 ∧ ∀ (x8 : ℕ), ↑{x9 ∈ {x9 ∈ Finset.Ico (x1 ^ x8 / (2 : ℕ)) (x1 ^ x8) | ∀ x10 < x8, HMod.hMod (x9 / x1 ^ x10) x1 ∈ x3 ∧ HMod.hMod (x9 / x1 ^ x10) x1 = HMod.hMod (x9 / x1 ^ (x8 - (1 : ℕ) - x10)) x1} | Even x9 ∧ ¬∃ x10 ∈ Finset.range (x9 + (1 : ℕ)), Nat.Prime x10 ∧ Nat.Prime (x9 - x10)}.card ≤ x7 * ((1 : ℝ) + ↑{x9 ∈ Finset.Ico (x1 ^ x8 / (2 : ℕ)) (x1 ^ x8) | ∀ x10 < x8, HMod.hMod (x9 / x1 ^ x10) x1 ∈ x3 ∧ HMod.hMod (x9 / x1 ^ x10) x1 = HMod.hMod (x9 / x1 ^ (x8 - (1 : ℕ) - x10)) x1}.card) ^ ((1 : ℝ) - x6)) := by
  intro x1 hx1 x3 hx3sub hx3card
  obtain ⟨C₁, hC₁, hs⟩ := h_small_k x1 hx1 x3 hx3sub hx3card
  obtain ⟨x6, C₂, hx60, hx61, hC₂, hl⟩ := h_large_k x1 hx1 x3 hx3sub hx3card
  refine ⟨x6, max C₁ C₂, hx60, hx61, lt_max_of_lt_left hC₁, fun x8 => ?_⟩
  have hrpow_nn : (0 : ℝ) ≤ ((1 : ℝ) + ↑{x9 ∈ Finset.Ico (x1 ^ x8 / (2 : ℕ)) (x1 ^ x8) | ∀ x10 < x8, HMod.hMod (x9 / x1 ^ x10) x1 ∈ x3 ∧ HMod.hMod (x9 / x1 ^ x10) x1 = HMod.hMod (x9 / x1 ^ (x8 - (1 : ℕ) - x10)) x1}.card) ^ ((1 : ℝ) - x6) := by positivity
  by_cases hk : x8 ≤ 2
  · exact le_trans (hs x8 hk x6 hx60 hx61) (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hrpow_nn)
  · exact le_trans (hl x8 (by omega)) (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hrpow_nn)
