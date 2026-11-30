import Mathlib

-- child 1 zh: 小 x 区间 100 ≤ x ≤ 10^7：已验证的光滑显式公式误差项 16(log(qx/δ)+4)² 在此与目标界同阶甚至更大，需要另外的输入（例如数值验证的零点或更精确的常数）。
-- child 1 en: Small range 100 ≤ x ≤ 10^7: here the error term 16(log(qx/δ)+4)² of the verified smoothed explicit formula is comparable to or larger than the target, so this range needs a different input such as numerically verified zeros or sharper constants.
-- child 2 zh: 大 x 区间 10^7 < x ≤ 10^8：该误差项远小于目标界的余量 √x(3/4 log x + 1/2 log q)，可由光滑显式公式、Trudgian 零点计数与去光滑化估计组合得到。
-- child 2 en: Large range 10^7 < x ≤ 10^8: that error term is well inside the slack √x(3/4 log x + 1/2 log q) of the target, so this range is the one to assemble from the smoothed explicit formula, the Trudgian zero count and an unsmoothing estimate.

theorem Conjectures.Cuts.Cut416788a4c4de96af0187ffaa
    (h₁ : (∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℝ) (x3 : ℕ) [x4 : NeZero x3] (x5 : DirichletCharacter ℂ x3), (100 : ℝ) ≤ x2 → x2 ≤ (10 : ℝ) ^ (8 : ℕ) → x2 ≤ (10 : ℝ) ^ (7 : ℕ) → (3 : ℕ) ≤ x3 → ↑x3 < √x2 → x5.IsPrimitive → x5 ≠ (1 : DirichletCharacter ℂ x3) → ‖∑ x12 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊, ↑(ArithmeticFunction.vonMangoldt x12) * x5 ↑x12‖ ≤ √x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log ↑x3))
    (h₂ : (∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℝ) (x3 : ℕ) [x4 : NeZero x3] (x5 : DirichletCharacter ℂ x3), (100 : ℝ) ≤ x2 → x2 ≤ (10 : ℝ) ^ (8 : ℕ) → (10 : ℝ) ^ (7 : ℕ) < x2 → (3 : ℕ) ≤ x3 → ↑x3 < √x2 → x5.IsPrimitive → x5 ≠ (1 : DirichletCharacter ℂ x3) → ‖∑ x12 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊, ↑(ArithmeticFunction.vonMangoldt x12) * x5 ↑x12‖ ≤ √x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log ↑x3)) :
    ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℝ) (x3 : ℕ) [x4 : NeZero x3] (x5 : DirichletCharacter ℂ x3), (100 : ℝ) ≤ x2 → x2 ≤ (10 : ℝ) ^ (8 : ℕ) → (3 : ℕ) ≤ x3 → ↑x3 < √x2 → x5.IsPrimitive → x5 ≠ (1 : DirichletCharacter ℂ x3) → ‖∑ x12 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊, ↑(ArithmeticFunction.vonMangoldt x12) * x5 ↑x12‖ ≤ √x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log ↑x3)) := by
  intro hG x2 x3 _ x5 hx hx8 hq hqx hprim hne
  by_cases h : x2 ≤ (10 : ℝ) ^ (7 : ℕ)
  · exact h₁ hG x2 x3 x5 hx hx8 h hq hqx hprim hne
  · exact h₂ hG x2 x3 x5 hx hx8 (not_le.mp h) hq hqx hprim hne
