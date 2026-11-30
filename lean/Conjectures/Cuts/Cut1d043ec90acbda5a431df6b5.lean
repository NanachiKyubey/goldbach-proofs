import Mathlib

-- child 1 zh: 在 100 到 10000 的有限段上，GRH 下加权素数特征和满足同一显式上界。
-- child 1 en: On 100 to 10000 the same explicit GRH bound holds for the prime-weighted character sum.
-- child 2 zh: 在 10000 到 10 的 8 次方这一段上，同一边界成立。
-- child 2 en: On 10000 to 10 to the 8 the same bound holds.

theorem Conjectures.Cuts.Cut1d043ec90acbda5a431df6b5
    (h₁ : ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℝ) (x3 : ℕ) [x4 : NeZero x3] (x5 : DirichletCharacter ℂ x3), (100 : ℝ) ≤ x2 → x2 ≤ (10 : ℝ) ^ (4 : ℕ) → (3 : ℕ) ≤ x3 → (↑x3 : ℝ) < √x2 → x5.IsPrimitive → x5 ≠ (1 : DirichletCharacter ℂ x3) → ‖∑ x12 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊ with Nat.Prime x12, (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) x12) : ℂ) * (x5 : ZMod x3 → ℂ) (↑x12 : ZMod x3)‖ ≤ √x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log (↑x3 : ℝ) * Real.log x2 / ((2 : ℝ) * Real.pi) + (3 / 8 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log (↑x3 : ℝ))))
    (h₂ : ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℝ) (x3 : ℕ) [x4 : NeZero x3] (x5 : DirichletCharacter ℂ x3), (10 : ℝ) ^ (4 : ℕ) ≤ x2 → x2 ≤ (10 : ℝ) ^ (8 : ℕ) → (3 : ℕ) ≤ x3 → (↑x3 : ℝ) < √x2 → x5.IsPrimitive → x5 ≠ (1 : DirichletCharacter ℂ x3) → ‖∑ x12 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊ with Nat.Prime x12, (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) x12) : ℂ) * (x5 : ZMod x3 → ℂ) (↑x12 : ZMod x3)‖ ≤ √x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log (↑x3 : ℝ) * Real.log x2 / ((2 : ℝ) * Real.pi) + (3 / 8 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log (↑x3 : ℝ))))
    : ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℝ) (x3 : ℕ) [x4 : NeZero x3] (x5 : DirichletCharacter ℂ x3), (100 : ℝ) ≤ x2 → x2 ≤ (10 : ℝ) ^ (8 : ℕ) → (3 : ℕ) ≤ x3 → (↑x3 : ℝ) < √x2 → x5.IsPrimitive → x5 ≠ (1 : DirichletCharacter ℂ x3) → ‖∑ x12 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊ with Nat.Prime x12, (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) x12) : ℂ) * (x5 : ZMod x3 → ℂ) (↑x12 : ZMod x3)‖ ≤ √x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log (↑x3 : ℝ) * Real.log x2 / ((2 : ℝ) * Real.pi) + (3 / 8 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log (↑x3 : ℝ))) := by
  intro hgrh x2 x3 hq x5 hA hB hC hD hE hF
  by_cases hx : x2 ≤ (10 : ℝ) ^ (4 : ℕ)
  · exact h₁ hgrh x2 x3 x5 hA hx hC hD hE hF
  · push Not at hx
    exact h₂ hgrh x2 x3 x5 (le_of_lt hx) hB hC hD hE hF
