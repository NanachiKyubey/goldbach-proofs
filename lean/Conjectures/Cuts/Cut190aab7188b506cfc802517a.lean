import Mathlib

-- child 1 zh: 无条件的平凡区间 x ≤ q²：同余类中至多 x/q+1 ≤ √x+1 项，每项 Λ(n) ≤ log x，且 −x/φ(q) ≤ 0；又 log q ≥ (log x)/2，故右端已足够大。
-- child 1 en: Unconditional trivial range x ≤ q²: the progression has at most x/q+1 ≤ √x+1 terms, each Λ(n) ≤ log x, and −x/φ(q) ≤ 0; since log q ≥ (log x)/2 the right side already dominates.
-- child 2 zh: 在 GRH 下，仅对 q² < x 的非平凡区间证明同一单侧上界（Grenié–Molteni 2019 推论 1 的核心情形）。
-- child 2 en: Under GRH, the same one-sided upper bound restricted to the nontrivial range q² < x (the core case of Grenié–Molteni 2019, Corollary 1).

theorem Conjectures.Cuts.Cut190aab7188b506cfc802517a
    (h₁ : ∀ (x2 : ℝ) (x3 x4 : ℕ), (100 : ℝ) ≤ x2 → (3 : ℕ) ≤ x3 → x4.Coprime x3 → x2 ≤ (↑x3 : ℝ) ^ (2 : ℕ) → ∑ x8 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊ with x8 ≡ x4 [MOD x3], ArithmeticFunction.vonMangoldt x8 - x2 / ↑x3.totient ≤ √x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log ↑x3))
    (h₂ : (∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℝ) (x3 x4 : ℕ), (100 : ℝ) ≤ x2 → (3 : ℕ) ≤ x3 → x4.Coprime x3 → (↑x3 : ℝ) ^ (2 : ℕ) < x2 → ∑ x8 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊ with x8 ≡ x4 [MOD x3], ArithmeticFunction.vonMangoldt x8 - x2 / ↑x3.totient ≤ √x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log ↑x3)) :
    ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℝ) (x3 x4 : ℕ), (100 : ℝ) ≤ x2 → (3 : ℕ) ≤ x3 → x4.Coprime x3 → ∑ x8 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊ with x8 ≡ x4 [MOD x3], ArithmeticFunction.vonMangoldt x8 - x2 / ↑x3.totient ≤ √x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log ↑x3)) := by
  intro hG x2 x3 x4 hx hq ha
  by_cases h : x2 ≤ (↑x3 : ℝ) ^ (2 : ℕ)
  · exact h₁ x2 x3 x4 hx hq ha h
  · exact h₂ hG x2 x3 x4 hx hq ha (not_le.mp h)
