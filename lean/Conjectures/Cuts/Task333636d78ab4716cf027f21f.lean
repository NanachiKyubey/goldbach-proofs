import Mathlib

theorem Conjectures.Cuts.Task333636d78ab4716cf027f21f : (∀ (x1 : ℕ), (1 : ℕ) ≤ x1 → (∀ x3 ∈ Finset.Ioc x1 ((2 : ℕ) * x1), ∀ (x5 : ℕ), Nat.Prime x5 → x5 ∣ x3 ^ (2 : ℕ) + (1 : ℕ) → x5 ^ (1000 : ℕ) ≤ x3 ^ (1323 : ℕ)) → ∑ x4 ∈ Finset.Ioc x1 ((2 : ℕ) * x1), Real.log ↑(x4 ^ (2 : ℕ) + (1 : ℕ)) ≤ ∑ x4 ∈ Finset.Ioc x1 ((2 : ℕ) * x1), ∑ x5 ∈ (x4 ^ (2 : ℕ) + (1 : ℕ)).divisors with x5 ^ (1000 : ℕ) ≤ ((2 : ℕ) * x1) ^ (1323 : ℕ) ∨ ¬Nat.Prime x5, ArithmeticFunction.vonMangoldt x5) := by
  intro X _hX hall
  apply Finset.sum_le_sum
  intro n hn
  have hn_le : n ≤ 2 * X := (Finset.mem_Ioc.mp hn).2
  calc
    Real.log (↑(n ^ 2 + 1 : ℕ) : ℝ) =
        ∑ d ∈ (n ^ 2 + 1).divisors, ArithmeticFunction.vonMangoldt d :=
      (ArithmeticFunction.vonMangoldt_sum (n := n ^ 2 + 1)).symm
    _ ≤ _ := by
      simp only [Finset.sum_filter]
      apply Finset.sum_le_sum
      intro d hd
      have hcond : d ^ 1000 ≤ (2 * X) ^ 1323 ∨ ¬ Nat.Prime d := by
        by_cases hp : Nat.Prime d
        · have hdvd : d ∣ n ^ 2 + 1 := (Nat.mem_divisors.mp hd).1
          exact Or.inl (le_trans (hall n hn d hp hdvd) (Nat.pow_le_pow_left hn_le 1323))
        · exact Or.inr hp
      simpa only [if_pos hcond] using
        (le_rfl : ArithmeticFunction.vonMangoldt d ≤ ArithmeticFunction.vonMangoldt d)
