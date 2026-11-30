import Mathlib

-- 前提 1 zh: 与冻结命题相同的短窗口例外集估计，但右端常数 x5 收紧为 x5/2，严格强于原命题。
-- 前提 1 en: The same short-window exceptional-set estimate, with the right-hand constant x5 tightened to x5/2.
-- 前提 2 zh: 初等算术事实：非负量不超过半个上界时，也不超过原上界。
-- 前提 2 en: Elementary arithmetic fact: a nonnegative quantity bounded by half a nonnegative bound is bounded by the bound.
-- 前提 3 zh: 对任意自然数 n 和指数 k，底数 1 + log n 的 k 次幂为正。
-- 前提 3 en: For every natural n and exponent k, the k-th power of 1 + log n is positive.

theorem Conjectures.Cuts.Cute5b2ccbc193459f41ed3c682
    (h₁ : (∀ (x1 : ℕ) (x2 : ℝ), (0 : ℝ) < x2 → ∀ (x4 : ℕ), ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ (x7 x8 : ℕ), x6 ≤ x7 → x8 ≤ x7 → (↑x7 : ℝ) ^ ((7 / 120 : ℝ) + x2) ≤ (↑x8 : ℝ) → ∀ (x12 x13 x14 : ℕ), (1 : ℕ) ≤ x14 → (↑x14 : ℝ) ≤ ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ x1 → x12 < x14 → x13 < x14 → x12.Coprime x14 → x13.Coprime x14 → (↑x8 : ℝ) < (↑x7 : ℝ) ^ (1 / 2 : ℝ) → (↑{x22 ∈ Finset.Icc (x7 - x8) x7 | Even x22 ∧ HMod.hMod x22 x14 = HMod.hMod (x12 + x13) x14 ∧ ¬(0 : ℕ) < {x23 ∈ Finset.range (x22 + (1 : ℕ)) | Nat.Prime x23 ∧ Nat.Prime (x22 - x23) ∧ HMod.hMod x23 x14 = x12 ∧ HMod.hMod (x22 - x23) x14 = x13}.card}.card : ℝ) ≤ (x5 / 2) * (↑x8 : ℝ) / ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ x4))
    (h₂ : ∀ (a x5 H D : ℝ), 0 ≤ a → 0 ≤ x5 → 0 ≤ H → 0 < D → a ≤ (x5 / 2) * H / D → a ≤ x5 * H / D)
    (h₃ : ∀ (n k : ℕ), 0 < (1 + Real.log (n : ℝ)) ^ k) :
    (∀ (x1 : ℕ) (x2 : ℝ), (0 : ℝ) < x2 → ∀ (x4 : ℕ), ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ (x7 x8 : ℕ), x6 ≤ x7 → x8 ≤ x7 → (↑x7 : ℝ) ^ ((7 / 120 : ℝ) + x2) ≤ (↑x8 : ℝ) → ∀ (x12 x13 x14 : ℕ), (1 : ℕ) ≤ x14 → (↑x14 : ℝ) ≤ ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ x1 → x12 < x14 → x13 < x14 → x12.Coprime x14 → x13.Coprime x14 → (↑x8 : ℝ) < (↑x7 : ℝ) ^ (1 / 2 : ℝ) → (↑{x22 ∈ Finset.Icc (x7 - x8) x7 | Even x22 ∧ HMod.hMod x22 x14 = HMod.hMod (x12 + x13) x14 ∧ ¬(0 : ℕ) < {x23 ∈ Finset.range (x22 + (1 : ℕ)) | Nat.Prime x23 ∧ Nat.Prime (x22 - x23) ∧ HMod.hMod x23 x14 = x12 ∧ HMod.hMod (x22 - x23) x14 = x13}.card}.card : ℝ) ≤ x5 * (↑x8 : ℝ) / ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ x4) := by
  intro x1 x2 hx2 x4
  rcases h₁ x1 x2 hx2 x4 with ⟨x5, hx5, x6, hx6⟩
  refine ⟨x5, hx5, x6, ?_⟩
  intro x7 x8 hx7 hx8 hx8lower x12 x13 x14 hx14 hx14log hx12 hx13 hx12cop hx13cop hx8sqrt
  exact h₂ _ x5 (↑x8) ((1 + Real.log (↑x7 : ℝ)) ^ x4)
    (Nat.cast_nonneg _) (le_of_lt hx5) (Nat.cast_nonneg _) (h₃ x7 x4)
    (hx6 x7 x8 hx7 hx8 hx8lower x12 x13 x14 hx14 hx14log hx12 hx13 hx12cop hx13cop hx8sqrt)
