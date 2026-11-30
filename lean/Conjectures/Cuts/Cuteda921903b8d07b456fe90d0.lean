import Mathlib

-- 拆法：对 GRH 条件下的 von Mangoldt 算术级数和做模数尺度二分为两个独立闭合前提。
-- 小模数区：x3 的平方不超过 x2；大模数区：x2 小于 x3 的平方。两区互补且不交。
-- 父题的每个实例都落在其中一个区，前提 h1 或 h2 分别给出该区的单侧上界。
-- child 1 zh: 小模数区（x3 平方不超过 x2）中的 GRH 单侧上界。
-- child 1 en: GRH one-sided upper bound in the small-modulus regime where x3 squared is at most x2.
-- child 2 zh: 大模数区（x2 小于 x3 平方）中的 GRH 单侧上界。
-- child 2 en: GRH one-sided upper bound in the large-modulus regime where x2 is below x3 squared.

theorem Conjectures.Cuts.Cuteda921903b8d07b456fe90d0
    (h1 : (∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℝ) (x3 x4 : ℕ), (100 : ℝ) ≤ x2 → (3 : ℕ) ≤ x3 → ((x3 : ℝ) ^ 2 ≤ x2) → x4.Coprime x3 → ∑ x8 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊ with x8 ≡ x4 [MOD x3], ArithmeticFunction.vonMangoldt x8 - x2 / ↑x3.totient ≤ √x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log ↑x3))
    (h2 : (∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℝ) (x3 x4 : ℕ), (100 : ℝ) ≤ x2 → (3 : ℕ) ≤ x3 → (x2 < (x3 : ℝ) ^ 2) → x4.Coprime x3 → ∑ x8 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊ with x8 ≡ x4 [MOD x3], ArithmeticFunction.vonMangoldt x8 - x2 / ↑x3.totient ≤ √x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log ↑x3)) :
    (∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℝ) (x3 x4 : ℕ), (100 : ℝ) ≤ x2 → (3 : ℕ) ≤ x3 → x4.Coprime x3 → ∑ x8 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊ with x8 ≡ x4 [MOD x3], ArithmeticFunction.vonMangoldt x8 - x2 / ↑x3.totient ≤ √x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log ↑x3) := by
  intro hG x2 x3 x4 h100 hx3 hcop
  by_cases hle : (x3 : ℝ) ^ 2 ≤ x2
  · exact h1 hG x2 x3 x4 h100 hx3 hle hcop
  · exact h2 hG x2 x3 x4 h100 hx3 (lt_of_not_ge hle) hcop
