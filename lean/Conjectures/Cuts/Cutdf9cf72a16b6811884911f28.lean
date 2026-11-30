import Mathlib

-- child 1 zh: 在广义黎曼假设下，证明严格大于模数平方的整数截点处的误差上界。
-- child 1 en: Under GRH, prove the discrepancy bound at integer cutoffs strictly above the square of the modulus.
-- child 2 zh: 在模数平方处，每个剩余类至多有 q 项，每项的冯·曼戈尔特权重至多为两倍的模数对数。
-- child 2 en: At the square of the modulus, each residue class has at most q terms, each with von Mangoldt weight at most twice the logarithm of the modulus.

theorem Conjectures.Cuts.Cutdf9cf72a16b6811884911f28
    (h₁ : (∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m) (s : ℂ),
      (1 / 2 : ℝ) < s.re → χ ≠ 1 ∨ s ≠ 1 → DirichletCharacter.LFunction χ s ≠ 0) →
      ∀ (n q a : ℕ), 100 ≤ n → 3 ≤ q → a.Coprime q → q ^ 2 < n →
        ∑ k ∈ Finset.Icc 1 n with k ≡ a [MOD q], ArithmeticFunction.vonMangoldt k -
          (n : ℝ) / (q.totient : ℝ) ≤
          √(n : ℝ) * (Real.log (n : ℝ) ^ 2 / (8 * Real.pi) +
            Real.log (q : ℝ) * Real.log (n : ℝ) / (2 * Real.pi) +
            (3 / 4 : ℝ) * Real.log (n : ℝ) + (1 / 2 : ℝ) * Real.log (q : ℝ)))
    (h₂ : ∀ (q a : ℕ), 3 ≤ q →
      ∑ k ∈ Finset.Icc 1 (q ^ 2) with k ≡ a [MOD q], ArithmeticFunction.vonMangoldt k ≤
        (q : ℝ) * (2 * Real.log (q : ℝ))) :
    ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℝ) (x3 x4 : ℕ), (100 : ℝ) ≤ x2 → (3 : ℕ) ≤ x3 → x4.Coprime x3 → ↑x3 ^ (2 : ℕ) < x2 → ∑ x9 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊ with x9 ≡ x4 [MOD x3], ArithmeticFunction.vonMangoldt x9 - x2 / ↑x3.totient ≤ √x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log ↑x3)) := by
  intro hGRH x q a hx hq ha hqx
  let n := ⌊x⌋₊
  let bound (t : ℝ) :=
    √t * (Real.log t ^ 2 / (8 * Real.pi) +
      Real.log (q : ℝ) * Real.log t / (2 * Real.pi) +
      (3 / 4 : ℝ) * Real.log t + (1 / 2 : ℝ) * Real.log (q : ℝ))
  have hx_nonneg : 0 ≤ x := by linarith
  have hn_le : (n : ℝ) ≤ x := Nat.floor_le hx_nonneg
  have hn : 100 ≤ n := Nat.le_floor (by simpa using hx)
  have hqn : q ^ 2 ≤ n := Nat.le_floor (by simpa using hqx.le)
  have hn_real : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hq_real : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hlog_n : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_real
  have hlog_q : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq_real
  have hlog_le : Real.log (n : ℝ) ≤ Real.log x :=
    Real.log_le_log (by linarith) hn_le
  have hbound : bound (n : ℝ) ≤ bound x := by
    dsimp only [bound]
    gcongr
  have hint :
      ∑ k ∈ Finset.Icc 1 n with k ≡ a [MOD q], ArithmeticFunction.vonMangoldt k -
        (n : ℝ) / (q.totient : ℝ) ≤ bound (n : ℝ) := by
    rcases hqn.eq_or_lt with heq | hlt
    · rw [← heq]
      have hq_nonneg : (0 : ℝ) ≤ q := by positivity
      have hboundary : (q : ℝ) * (2 * Real.log (q : ℝ)) ≤ bound ((q ^ 2 : ℕ) : ℝ) := by
        dsimp only [bound]
        rw [Nat.cast_pow, Real.sqrt_sq hq_nonneg, Real.log_pow]
        apply mul_le_mul_of_nonneg_left _ hq_nonneg
        have hfirst : 0 ≤ ((2 : ℝ) * Real.log (q : ℝ)) ^ 2 / (8 * Real.pi) := by
          positivity
        have hsecond : 0 ≤ Real.log (q : ℝ) * (2 * Real.log (q : ℝ)) / (2 * Real.pi) := by
          positivity
        push_cast
        linarith
      exact (sub_le_self _ (by positivity)).trans ((h₂ q a hq).trans hboundary)
    · exact h₁ hGRH n q a hn hq ha hlt
  change _ - x / (q.totient : ℝ) ≤ bound x
  have hmain : (n : ℝ) / (q.totient : ℝ) ≤ x / (q.totient : ℝ) :=
    div_le_div_of_nonneg_right hn_le (by positivity)
  exact (sub_le_sub_left hmain _).trans (hint.trans hbound)
