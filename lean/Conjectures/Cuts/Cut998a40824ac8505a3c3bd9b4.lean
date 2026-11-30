import Mathlib

-- child 1 zh: 只在整数端点估计本原非主特征的素数和，允许端点等于模数的平方。
-- child 1 en: Bound the prime sum for primitive nonprincipal characters at integer endpoints, including the square of the modulus.
-- child 2 zh: 对固定模数，误差上界在实区间 [100, ∞) 上单调递增。
-- child 2 en: For each fixed modulus, the error bound is nondecreasing on [100, ∞).
theorem Conjectures.Cuts.Cut998a40824ac8505a3c3bd9b4
    (h₁ : (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
        (1 / 2 : ℝ) < s.re → χ ≠ (1 : DirichletCharacter ℂ q) ∨ s ≠ (1 : ℂ) →
        DirichletCharacter.LFunction χ s ≠ (0 : ℂ)) →
      ∀ (n q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        100 ≤ n → n ≤ 10 ^ 8 → 3 ≤ q → q ^ 2 ≤ n → q ^ 2 < 10 ^ 8 →
        χ.IsPrimitive → χ ≠ (1 : DirichletCharacter ℂ q) →
        ‖∑ p ∈ Finset.Icc (1 : ℕ) n with Nat.Prime p,
          (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) p) : ℂ) *
            (χ : ZMod q → ℂ) (↑p : ZMod q)‖ ≤
          √(n : ℝ) * (Real.log (n : ℝ) ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) +
            Real.log (q : ℝ) * Real.log (n : ℝ) / ((2 : ℝ) * Real.pi) +
            (3 / 8 : ℝ) * Real.log (n : ℝ) + (1 / 2 : ℝ) * Real.log (q : ℝ)))
    (h₂ : ∀ (q : ℕ), 3 ≤ q →
      MonotoneOn (fun x : ℝ =>
        √x * (Real.log x ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) +
          Real.log (q : ℝ) * Real.log x / ((2 : ℝ) * Real.pi) +
          (3 / 8 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (q : ℝ)))
        (Set.Ici (100 : ℝ))) :
    ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℝ) (x3 : ℕ) [x4 : NeZero x3] (x5 : DirichletCharacter ℂ x3), (100 : ℝ) ≤ x2 → x2 ≤ (10 : ℝ) ^ (8 : ℕ) → (3 : ℕ) ≤ x3 → (↑x3 : ℝ) < √x2 → x5.IsPrimitive → x5 ≠ (1 : DirichletCharacter ℂ x3) → ‖∑ x12 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊ with Nat.Prime x12, (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) x12) : ℂ) * (x5 : ZMod x3 → ℂ) (↑x12 : ZMod x3)‖ ≤ √x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log (↑x3 : ℝ) * Real.log x2 / ((2 : ℝ) * Real.pi) + (3 / 8 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log (↑x3 : ℝ))) := by
  intro hGRH x q inst χ hx hMax hq hqx hPrimitive hNonprincipal
  have hx0 : 0 ≤ x := by linarith
  have hSquare : (q : ℝ) ^ 2 < x := by
    calc
      (q : ℝ) ^ 2 < (√x) ^ 2 := pow_lt_pow_left₀ hqx (Nat.cast_nonneg q) (by decide)
      _ = x := Real.sq_sqrt hx0
  have hn : 100 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hnMax : ⌊x⌋₊ ≤ 10 ^ 8 := Nat.floor_le_of_le (by exact_mod_cast hMax)
  have hnSquare : q ^ 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hSquare.le)
  have hqMax : q ^ 2 < 10 ^ 8 := by exact_mod_cast hSquare.trans_le hMax
  have hRealFloor : (100 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hn
  exact (h₁ hGRH ⌊x⌋₊ q χ hn hnMax hq hnSquare hqMax hPrimitive hNonprincipal).trans
    (h₂ q hq hRealFloor hx (Nat.floor_le hx0))
