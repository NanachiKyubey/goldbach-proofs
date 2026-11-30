import Mathlib

-- child 1 zh: 数字集中含有一个不小于底数一半的数字时，禁邻数字族上半部分的哥猜例外仍具幂节省（真正的解析核）。
-- child 1 en: When the digit set contains a digit at least half the base, Goldbach exceptions on the upper half of the forbidden-neighbour family stay power-sparse; this is the analytic core.
-- child 2 zh: 数字集全部位于底数下半时，上半区间里根本没有符合条件的数字串，命题真空成立。
-- child 2 en: When every digit lies in the lower half of the alphabet, the upper half-range contains no admissible digit string and the claim holds vacuously.

theorem Conjectures.Cuts.Cuta3a2d49a1d41e090468947b9
    (h₁ : ∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∀ x3 ⊆ Finset.range x1, (2 : ℕ) ≤ x3.card → (3 : ℕ) ≤ x3.card → (∃ x4 ∈ x3, x1 / 2 ≤ x4) → ∃ (x7 : ℝ) (x8 : ℝ), (0 : ℝ) < x7 ∧ x7 < (1 : ℝ) ∧ (0 : ℝ) < x8 ∧ ∀ (x9 : ℕ), ↑{x10 ∈ {x10 ∈ Finset.Ico (x1 ^ x9 / (2 : ℕ)) (x1 ^ x9) | (∀ x11 < x9, x10 / x1 ^ x11 % x1 ∈ x3) ∧ ∀ x11 < x9, x11 + (1 : ℕ) < x9 → x10 / x1 ^ x11 % x1 ≠ x10 / x1 ^ (x11 + (1 : ℕ)) % x1} | Even x10 ∧ ¬∃ x11 ∈ Finset.range (x10 + (1 : ℕ)), Nat.Prime x11 ∧ Nat.Prime (x10 - x11)}.card ≤ x8 * ((1 : ℝ) + ↑{x10 ∈ Finset.Ico (x1 ^ x9 / (2 : ℕ)) (x1 ^ x9) | (∀ x11 < x9, x10 / x1 ^ x11 % x1 ∈ x3) ∧ ∀ x11 < x9, x11 + (1 : ℕ) < x9 → x10 / x1 ^ x11 % x1 ≠ x10 / x1 ^ (x11 + (1 : ℕ)) % x1}.card) ^ ((1 : ℝ) - x7))
    (h₂ : ∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∀ x3 ⊆ Finset.range x1, (2 : ℕ) ≤ x3.card → (3 : ℕ) ≤ x3.card → (∀ x4 ∈ x3, x4 < x1 / 2) → ∃ (x7 : ℝ) (x8 : ℝ), (0 : ℝ) < x7 ∧ x7 < (1 : ℝ) ∧ (0 : ℝ) < x8 ∧ ∀ (x9 : ℕ), ↑{x10 ∈ {x10 ∈ Finset.Ico (x1 ^ x9 / (2 : ℕ)) (x1 ^ x9) | (∀ x11 < x9, x10 / x1 ^ x11 % x1 ∈ x3) ∧ ∀ x11 < x9, x11 + (1 : ℕ) < x9 → x10 / x1 ^ x11 % x1 ≠ x10 / x1 ^ (x11 + (1 : ℕ)) % x1} | Even x10 ∧ ¬∃ x11 ∈ Finset.range (x10 + (1 : ℕ)), Nat.Prime x11 ∧ Nat.Prime (x10 - x11)}.card ≤ x8 * ((1 : ℝ) + ↑{x10 ∈ Finset.Ico (x1 ^ x9 / (2 : ℕ)) (x1 ^ x9) | (∀ x11 < x9, x10 / x1 ^ x11 % x1 ∈ x3) ∧ ∀ x11 < x9, x11 + (1 : ℕ) < x9 → x10 / x1 ^ x11 % x1 ≠ x10 / x1 ^ (x11 + (1 : ℕ)) % x1}.card) ^ ((1 : ℝ) - x7)) :
    (∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∀ x3 ⊆ Finset.range x1, (2 : ℕ) ≤ x3.card → (3 : ℕ) ≤ x3.card → ∃ (x7 : ℝ) (x8 : ℝ), (0 : ℝ) < x7 ∧ x7 < (1 : ℝ) ∧ (0 : ℝ) < x8 ∧ ∀ (x9 : ℕ), ↑{x10 ∈ {x10 ∈ Finset.Ico (x1 ^ x9 / (2 : ℕ)) (x1 ^ x9) | (∀ x11 < x9, x10 / x1 ^ x11 % x1 ∈ x3) ∧ ∀ x11 < x9, x11 + (1 : ℕ) < x9 → x10 / x1 ^ x11 % x1 ≠ x10 / x1 ^ (x11 + (1 : ℕ)) % x1} | Even x10 ∧ ¬∃ x11 ∈ Finset.range (x10 + (1 : ℕ)), Nat.Prime x11 ∧ Nat.Prime (x10 - x11)}.card ≤ x8 * ((1 : ℝ) + ↑{x10 ∈ Finset.Ico (x1 ^ x9 / (2 : ℕ)) (x1 ^ x9) | (∀ x11 < x9, x10 / x1 ^ x11 % x1 ∈ x3) ∧ ∀ x11 < x9, x11 + (1 : ℕ) < x9 → x10 / x1 ^ x11 % x1 ≠ x10 / x1 ^ (x11 + (1 : ℕ)) % x1}.card) ^ ((1 : ℝ) - x7)) := by
  intro x1 hx1 x3 hx3 hcard h3
  by_cases h : ∃ x4 ∈ x3, x1 / 2 ≤ x4
  · exact h₁ x1 hx1 x3 hx3 hcard h3 h
  · exact h₂ x1 hx1 x3 hx3 hcard h3 (fun x4 hx4 => by
      have hlt : ¬ (x1 / 2 ≤ x4) := fun hle => h ⟨x4, hx4, hle⟩
      omega)
