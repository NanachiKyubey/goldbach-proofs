import Mathlib

-- child 1 zh: 下段 x2 ≤ 1000 时该显式界成立。
-- child 1 en: Lower segment x2 at most one thousand.
-- child 2 zh: 上段 1000 < x2 时该显式界成立。
-- child 2 en: Upper segment above one thousand.

theorem Conjectures.Cuts.Cut1cee2a837b3247dd9c793ae5
    (h₁ : (∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℝ) (x3 : ℕ) [x4 : NeZero x3] (x5 : DirichletCharacter ℂ x3), (100 : ℝ) ≤ x2 → x2 ≤ (1000 : ℝ) → x2 ≤ (10 : ℝ) ^ (4 : ℕ) → (3 : ℕ) ≤ x3 → ↑x3 < √x2 → x5.IsPrimitive → x5 ≠ (1 : DirichletCharacter ℂ x3) → ‖∑ x12 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊ with Nat.Prime x12, ↑(ArithmeticFunction.vonMangoldt x12) * x5 ↑x12‖ ≤ √x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) + (3 / 8 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log ↑x3))
    (h₂ : (∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℝ) (x3 : ℕ) [x4 : NeZero x3] (x5 : DirichletCharacter ℂ x3), (100 : ℝ) ≤ x2 → (1000 : ℝ) < x2 → x2 ≤ (10 : ℝ) ^ (4 : ℕ) → (3 : ℕ) ≤ x3 → ↑x3 < √x2 → x5.IsPrimitive → x5 ≠ (1 : DirichletCharacter ℂ x3) → ‖∑ x12 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊ with Nat.Prime x12, ↑(ArithmeticFunction.vonMangoldt x12) * x5 ↑x12‖ ≤ √x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) + (3 / 8 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log ↑x3)) :
    ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℝ) (x3 : ℕ) [x4 : NeZero x3] (x5 : DirichletCharacter ℂ x3), (100 : ℝ) ≤ x2 → x2 ≤ (10 : ℝ) ^ (4 : ℕ) → (3 : ℕ) ≤ x3 → ↑x3 < √x2 → x5.IsPrimitive → x5 ≠ (1 : DirichletCharacter ℂ x3) → ‖∑ x12 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊ with Nat.Prime x12, ↑(ArithmeticFunction.vonMangoldt x12) * x5 ↑x12‖ ≤ √x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) + (3 / 8 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log ↑x3)) := by
  intro hG x2 x3 hNe x5 h100 h1e4 h3 hsqrt hprim hne1
  haveI := hNe
  by_cases hB : x2 ≤ (1000 : ℝ)
  · exact h₁ hG x2 x3 x5 h100 hB h1e4 h3 hsqrt hprim hne1
  · exact h₂ hG x2 x3 x5 h100 (lt_of_not_ge hB) h1e4 h3 hsqrt hprim hne1
