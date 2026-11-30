import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

-- child 1 zh: 当模数至少为横坐标平方根的一半时，无条件得到同一单侧上界。
-- child 1 en: Prove the same upper bound unconditionally for moduli at least half the square root of the argument.
-- child 2 zh: 给定 GRH，只需检查模数满足 4q² < m 的素数幂跳点。
-- child 2 en: Under GRH, retain only prime-power jumps satisfying 4q² < m.

theorem Conjectures.Cuts.Cut168b835feb95be89b9dcf0a0
    (largeModulus : ∀ (x : ℝ) (q a : ℕ), 100 ≤ x → 3 ≤ q →
      (1 / 2 : ℝ) * √x ≤ (q : ℝ) →
      (∑ t ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun t => Nat.ModEq q t a),
        ArithmeticFunction.vonMangoldt t) - x / (q.totient : ℝ) ≤
        √x * (Real.log x ^ 2 / (8 * Real.pi) +
          Real.log (q : ℝ) * Real.log x / (2 * Real.pi) +
          (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (q : ℝ)))
    (smallModulus :
      (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
        (1 / 2 : ℝ) < s.re → χ ≠ 1 ∨ s ≠ 1 → DirichletCharacter.LFunction χ s ≠ 0) →
      ∀ (m q a : ℕ), 100 < m → m < 10 ^ 8 → 3 ≤ q → a.Coprime q →
        4 * q ^ 2 < m → Nat.ModEq q m a → IsPrimePow m →
        (∑ t ∈ (Finset.Icc 1 m).filter (fun t => Nat.ModEq q t a),
          ArithmeticFunction.vonMangoldt t) - (m : ℝ) / (q.totient : ℝ) ≤
          √(m : ℝ) * (Real.log (m : ℝ) ^ 2 / (8 * Real.pi) +
            Real.log (q : ℝ) * Real.log (m : ℝ) / (2 * Real.pi) +
            (3 / 4 : ℝ) * Real.log (m : ℝ) + (1 / 2 : ℝ) * Real.log (q : ℝ))) :
    ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 x3 x4 : ℕ), (100 : ℕ) < x2 → x2 < (10 : ℕ) ^ (8 : ℕ) → (3 : ℕ) ≤ x3 → x4.Coprime x3 → x3 ^ (2 : ℕ) ≤ x2 → (9 : ℕ) * x3 ^ (2 : ℕ) < (4 : ℕ) * (x2 + (1 : ℕ)) → x2 ≡ x4 [MOD x3] → IsPrimePow x2 → ∑ x13 ∈ Finset.Icc (1 : ℕ) x2 with x13 ≡ x4 [MOD x3], ArithmeticFunction.vonMangoldt x13 - ↑x2 / ↑x3.totient ≤ √↑x2 * (Real.log ↑x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x3 * Real.log ↑x2 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log ↑x2 + (1 / 2 : ℝ) * Real.log ↑x3)) := by
  intro grh m q a hmLo hmHi hq ha _ _ hResidue hPrimePower
  by_cases hLarge : (1 / 2 : ℝ) * √(m : ℝ) ≤ (q : ℝ)
  · have hm100 : (100 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmLo.le
    simpa only [Nat.floor_natCast] using largeModulus (m : ℝ) q a hm100 hq hLarge
  · have hLt : (q : ℝ) < (1 / 2 : ℝ) * √(m : ℝ) := lt_of_not_ge hLarge
    have hScaled : 2 * (q : ℝ) < √(m : ℝ) := by linarith only [hLt]
    have hSquared : (2 * (q : ℝ)) ^ 2 < (√(m : ℝ)) ^ 2 :=
      pow_lt_pow_left₀ hScaled (by positivity) (by decide)
    have hReal : 4 * (q : ℝ) ^ 2 < (m : ℝ) := by
      nlinarith only [hSquared, Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) m)]
    have hNat : 4 * q ^ 2 < m := by exact_mod_cast hReal
    exact smallModulus grh m q a hmLo hmHi hq ha hNat hResidue hPrimePower
