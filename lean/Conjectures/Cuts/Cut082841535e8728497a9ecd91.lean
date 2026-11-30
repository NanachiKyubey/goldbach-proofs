import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-!
阈值理由为 tsum_reference_zero_bound 给出的下端修正 A = 64 log d + 465 对 log d 线性且没有 δ/T 可缩小因子，在小 y 端单独就超预算近 10 倍，而预算 B 按 √y·log²y 增长，到 y = 10^4 时该成本只占预算的 0.42 倍并留出余量，因此 10^4 是这条路线从必死转为有余量的分界，两侧分开构成有意义的归约。
The threshold 10^4 separates failure of this route's lower-end budget from available headroom because tsum_reference_zero_bound gives A = 64 log d + 465, linear in log d with no shrinking δ/T factor and costing nearly ten budgets at small y, while B grows as √y·log²y and A/B reaches 0.42 at y = 10^4, making the split a meaningful reduction.

| y, d | B | A = 64 log d + 465 | A/B |
| 73.2, 9 | 56.067 | 605.622 | 10.80 |
| 100, 10 | 71.366 | 612.365 | 8.89 |
| 10^4, 100 | 1933.622 | 759.731 | 0.42 |
-/

theorem Conjectures.Cuts.Cut082841535e8728497a9ecd91
    (h₁ :
      (∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℝ) (x3 : ℕ) [x4 : NeZero x3] (x5 : DirichletCharacter ℂ x3), (10 : ℝ) ^ (4 : ℕ) ≤ x2 → (3 : ℕ) ≤ x3 → √x2 ≤ ↑x3 → x5 ≠ (1 : DirichletCharacter ℂ x3) → ‖∑ x10 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊, ↑(ArithmeticFunction.vonMangoldt x10) * x5 ↑x10‖ ≤ √x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log ↑x3))
    (h₂ :
      (∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℝ) (x3 : ℕ) [x4 : NeZero x3] (x5 : DirichletCharacter ℂ x3), 73.2 ≤ x2 → x2 < (10 : ℝ) ^ (4 : ℕ) → (3 : ℕ) ≤ x3 → √x2 ≤ ↑x3 → x5 ≠ (1 : DirichletCharacter ℂ x3) → ‖∑ x10 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊, ↑(ArithmeticFunction.vonMangoldt x10) * x5 ↑x10‖ ≤ √x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log ↑x3)) :
    ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℝ) (x3 : ℕ) [x4 : NeZero x3] (x5 : DirichletCharacter ℂ x3), 73.2 ≤ x2 → (3 : ℕ) ≤ x3 → √x2 ≤ ↑x3 → x5 ≠ (1 : DirichletCharacter ℂ x3) → ‖∑ x10 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊, ↑(ArithmeticFunction.vonMangoldt x10) * x5 ↑x10‖ ≤ √x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log ↑x3)) := by
  intro hGRH y d _ χ hy hd hdy hχ
  by_cases hcut : (10 : ℝ) ^ (4 : ℕ) ≤ y
  · exact h₁ hGRH y d χ hcut hd hdy hχ
  · exact h₂ hGRH y d χ hy (lt_of_not_ge hcut) hd hdy hχ
