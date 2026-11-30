import Mathlib

-- child 1 zh: 下半窗的有限段：起点满足 10⁶ ≤ x1 且 √x1 ≤ 1000 时，下半窗至少有 ⌊(1/2)log²x1⌋ 个良好整数。
-- child 1 en: Finite part of the lower half-window: for starts with 10^6 <= x1 and sqrt x1 <= 1000 the lower window carries at least floor(log^2 x1 / 2) good integers.
-- child 2 zh: 下半窗的高段：起点满足 √x1 > 1000 时，下半窗同样至少有 ⌊(1/2)log²x1⌋ 个良好整数。
-- child 2 en: Upper part of the lower half-window: for starts with sqrt x1 > 1000 the same window carries at least floor(log^2 x1 / 2) good integers.

theorem Conjectures.Cuts.Cutbb7e1729ab87af5294f7fae0
    (h₁ : ∀ (x1 : ℕ), (1000000 : ℕ) ≤ x1 → Nat.sqrt x1 ≤ 1000 → ⌊(1 / 2 : ℝ) * Real.log ↑x1 ^ (2 : ℕ)⌋₊ ≤ {x3 ∈ Finset.Ioc x1 ⌊↑x1 + (61 : ℝ) * Real.log ↑x1 ^ (2 : ℕ)⌋₊ | (0 : ℕ) < {x4 ∈ Finset.range (x3 + (1 : ℕ)) | Nat.Prime x4 ∧ Odd x4 ∧ Nat.Prime (x3 - x4) ∧ Odd (x3 - x4)}.card}.card)
    (h₂ : ∀ (x1 : ℕ), (1000000 : ℕ) ≤ x1 → 1000 < Nat.sqrt x1 → ⌊(1 / 2 : ℝ) * Real.log ↑x1 ^ (2 : ℕ)⌋₊ ≤ {x3 ∈ Finset.Ioc x1 ⌊↑x1 + (61 : ℝ) * Real.log ↑x1 ^ (2 : ℕ)⌋₊ | (0 : ℕ) < {x4 ∈ Finset.range (x3 + (1 : ℕ)) | Nat.Prime x4 ∧ Odd x4 ∧ Nat.Prime (x3 - x4) ∧ Odd (x3 - x4)}.card}.card) :
    (∀ (x1 : ℕ), (1000000 : ℕ) ≤ x1 → ⌊(1 / 2 : ℝ) * Real.log ↑x1 ^ (2 : ℕ)⌋₊ ≤ {x3 ∈ Finset.Ioc x1 ⌊↑x1 + (61 : ℝ) * Real.log ↑x1 ^ (2 : ℕ)⌋₊ | (0 : ℕ) < {x4 ∈ Finset.range (x3 + (1 : ℕ)) | Nat.Prime x4 ∧ Odd x4 ∧ Nat.Prime (x3 - x4) ∧ Odd (x3 - x4)}.card}.card) := by
  intro x1 hx1
  by_cases h : Nat.sqrt x1 ≤ 1000
  · exact h₁ x1 hx1 h
  · exact h₂ x1 hx1 (lt_of_not_ge h)
