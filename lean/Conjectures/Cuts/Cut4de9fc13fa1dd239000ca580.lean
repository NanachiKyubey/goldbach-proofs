import Mathlib

-- child 1 zh: 用奇特征的剩余类配对和有理对数证书，无条件验证整数截点至 500 的初始区间。
-- child 1 en: Certify the initial band through integer cutoff 500 by odd residue pairing and rational logarithm enclosures, without a zero hypothesis.
-- child 2 zh: 在整数截点超过 500 且模数小于 7 时，证明原奇本原特征和上界。
-- child 2 en: Bound the odd primitive twist above integer cutoff 500 for moduli below seven.
-- child 3 zh: 在整数截点超过 500 且模数至少为 7 时，证明同一个上界。
-- child 3 en: Bound the same odd primitive twist above integer cutoff 500 for moduli at least seven.

theorem Conjectures.Cuts.Cut4de9fc13fa1dd239000ca580
  (hInitial : ∀ (x : ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      100 ≤ x → ⌊x⌋₊ ≤ 500 → 3 ≤ q → (q : ℝ) < Real.sqrt x → χ.Odd →
      ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)‖ ≤
        Real.sqrt x * (Real.log x ^ 2 / (8 * Real.pi) + Real.log (q : ℝ) * Real.log x / (2 * Real.pi) +
          (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (q : ℝ)))
  (hSmall : (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (z : ℂ),
      (1 / 2 : ℝ) < z.re → χ ≠ 1 ∨ z ≠ 1 → χ.LFunction z ≠ 0) →
    ∀ (x : ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      100 ≤ x → x ≤ (10 : ℝ)^8 → 500 < ⌊x⌋₊ → 3 ≤ q → q < 7 →
      (q : ℝ) < Real.sqrt x → χ.IsPrimitive → χ ≠ 1 → χ.Odd →
      ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)‖ ≤
        Real.sqrt x * (Real.log x ^ 2 / (8 * Real.pi) + Real.log (q : ℝ) * Real.log x / (2 * Real.pi) +
          (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (q : ℝ)))
  (hLarge : (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (z : ℂ),
      (1 / 2 : ℝ) < z.re → χ ≠ 1 ∨ z ≠ 1 → χ.LFunction z ≠ 0) →
    ∀ (x : ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      100 ≤ x → x ≤ (10 : ℝ)^8 → 500 < ⌊x⌋₊ → 3 ≤ q → 7 ≤ q →
      (q : ℝ) < Real.sqrt x → χ.IsPrimitive → χ ≠ 1 → χ.Odd →
      ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)‖ ≤
        Real.sqrt x * (Real.log x ^ 2 / (8 * Real.pi) + Real.log (q : ℝ) * Real.log x / (2 * Real.pi) +
          (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (q : ℝ))) : ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℝ) (x3 : ℕ) [x4 : NeZero x3] (x5 : DirichletCharacter ℂ x3), (100 : ℝ) ≤ x2 → x2 ≤ (10 : ℝ) ^ (8 : ℕ) → (3 : ℕ) ≤ x3 → ↑x3 < √x2 → x5.IsPrimitive → x5 ≠ (1 : DirichletCharacter ℂ x3) → x5.Odd → ‖∑ x13 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊, ↑(ArithmeticFunction.vonMangoldt x13) * x5 ↑x13‖ ≤ √x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log ↑x3)) := by
  intro hGRH x q _ χ hx hx' hq hqx hp hn ho
  by_cases hx₀ : ⌊x⌋₊ ≤ 500
  · exact hInitial x q χ hx hx₀ hq hqx ho
  · by_cases hq₀ : q < 7
    · exact hSmall hGRH x q χ hx hx' (Nat.lt_of_not_ge hx₀) hq hq₀ hqx hp hn ho
    · exact hLarge hGRH x q χ hx hx' (Nat.lt_of_not_ge hx₀) hq (Nat.le_of_not_gt hq₀) hqx hp hn ho
