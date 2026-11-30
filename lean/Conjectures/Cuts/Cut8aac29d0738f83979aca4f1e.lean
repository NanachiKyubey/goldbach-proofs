import Mathlib
import Conjectures.Cuts.Task3acaff6203f6dd6bfb762bef

-- child 1 zh: 在 GRH 下，当 x ≥ 10^8 且 q^2 < x 时，算术级数中 von Mangoldt 和误差的上界。
-- child 1 en: Under GRH, the upper progression bound for x at least 10^8 with q^2 < x.
-- child 2 zh: 在 GRH 下，同一上界在小范围 100 ≤ x < 10^8 且 q^2 < x 上成立。
-- child 2 en: Under GRH, the same upper bound on the small range 100 <= x < 10^8 with q^2 < x.
-- The boundary case x <= q^2 is the proved unconditional module Task3acaff6203f6dd6bfb762bef.

theorem Conjectures.Cuts.Cut8aac29d0738f83979aca4f1e
    (h₁ : ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℝ) (x3 x4 : ℕ), (100 : ℝ) ≤ x2 → (3 : ℕ) ≤ x3 → x4.Coprime x3 → ↑x3 ^ (2 : ℕ) < x2 → (10 : ℝ) ^ (8 : ℕ) ≤ x2 → ∑ x10 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊ with x10 ≡ x4 [MOD x3], ArithmeticFunction.vonMangoldt x10 - x2 / ↑x3.totient ≤ √x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log ↑x3)))
    (h₂ : ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℝ) (x3 x4 : ℕ), (100 : ℝ) ≤ x2 → (3 : ℕ) ≤ x3 → x4.Coprime x3 → ↑x3 ^ (2 : ℕ) < x2 → x2 < (10 : ℝ) ^ (8 : ℕ) → ∑ x10 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊ with x10 ≡ x4 [MOD x3], ArithmeticFunction.vonMangoldt x10 - x2 / ↑x3.totient ≤ √x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log ↑x3))) :
    ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℝ) (x3 x4 : ℕ), (100 : ℝ) ≤ x2 → (3 : ℕ) ≤ x3 → x4.Coprime x3 → ↑x3 ≤ √x2 → ∑ x9 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊ with x9 ≡ x4 [MOD x3], ArithmeticFunction.vonMangoldt x9 - x2 / ↑x3.totient ≤ √x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log ↑x3)) := by
  intro hG x q a hx hq ha _hqx
  by_cases hq2 : (↑q : ℝ) ^ (2 : ℕ) < x
  · by_cases h8 : (10 : ℝ) ^ (8 : ℕ) ≤ x
    · exact h₁ hG x q a hx hq ha hq2 h8
    · exact h₂ hG x q a hx hq ha hq2 (not_le.mp h8)
  · exact Conjectures.Cuts.Task3acaff6203f6dd6bfb762bef x q a hx hq ha (not_lt.mp hq2)
