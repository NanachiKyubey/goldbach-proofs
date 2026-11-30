import Mathlib

theorem Conjectures.Cuts.Task3b829caea1fc767c18490302 : (∀ (x1 : ℕ),   x1 = (0 : ℕ) →     have x3 : ℕ → ℝ := fun (x3 : ℕ) => ∑ x4 ∈ Finset.Ioc x3 ((2 : ℕ) * x3), ∑ x5 ∈ (x4 ^ (2 : ℕ) + (1 : ℕ)).divisors with x5 ^ (100000 : ℕ) ≤ ((2 : ℕ) * x3) ^ (132301 : ℕ) ∨ ¬Nat.Prime x5, ArithmeticFunction.vonMangoldt x5;     ∃ (x4 : ℕ), Max.max x1 (1 : ℕ) ≤ x4 ∧ x3 x4 < (2 : ℝ) * ↑x4 * Real.log ↑x4) := by
  dsimp only
  intro B hB
  subst B
  refine ⟨2, by norm_num, ?_⟩
  have h4 : (2 * 2 : ℕ) ^ 132301 = 2 ^ 264602 := by
    rw [show (2 * 2 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  have h5 : (5 : ℕ) ^ 100000 ≤ (2 * 2) ^ 132301 := by
    rw [h4]
    have hbase : (5 : ℕ) ^ 4 < 2 ^ 10 := by norm_num
    have h := Nat.pow_lt_pow_left hbase (by norm_num : 25000 ≠ 0)
    rw [← pow_mul, ← pow_mul] at h
    norm_num at h
    exact h.le.trans (Nat.pow_le_pow_right (by norm_num : (0 : ℕ) < 2) (by norm_num : 250000 ≤ 264602))
  have h17 : ¬ (17 : ℕ) ^ 100000 ≤ (2 * 2) ^ 132301 := by
    rw [h4]
    have hbase : (2 : ℕ) ^ 8 < 17 ^ 2 := by norm_num
    have h := Nat.pow_lt_pow_left hbase (by norm_num : 50000 ≠ 0)
    rw [← pow_mul, ← pow_mul] at h
    have h' : (2 : ℕ) ^ 400000 < 17 ^ 100000 := by
      simpa only [show (8 : ℕ) * 50000 = 400000 by norm_num,
        show (2 : ℕ) * 50000 = 100000 by norm_num] using h
    have hpow : (2 : ℕ) ^ 264602 ≤ 2 ^ 400000 :=
      Nat.pow_le_pow_right (by norm_num : (0 : ℕ) < 2) (by norm_num : 264602 ≤ 400000)
    exact not_le.mpr (hpow.trans_lt h')
  have h2pow : (2 : ℕ) ^ 100000 ≤ (2 * 2) ^ 132301 := by
    rw [h4]
    exact Nat.pow_le_pow_right (by norm_num : (0 : ℕ) < 2) (by norm_num : 100000 ≤ 264602)
  have hdiv10 : (3 ^ 2 + 1).divisors = {1, 2, 5, 10} := by decide
  have hdiv17 : (4 ^ 2 + 1).divisors = {1, 17} := by decide
  rw [show Finset.Ioc (2 : ℕ) 4 = {3, 4} by decide,
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)),
    Finset.sum_singleton, hdiv10, hdiv17, Finset.sum_filter, Finset.sum_filter]
  have hc1 : (1 : ℕ) ^ 100000 ≤ (2 * 2) ^ 132301 ∨ ¬Nat.Prime 1 := Or.inr (by decide)
  have hc2 : (2 : ℕ) ^ 100000 ≤ (2 * 2) ^ 132301 ∨ ¬Nat.Prime 2 := Or.inl h2pow
  have hc5 : (5 : ℕ) ^ 100000 ≤ (2 * 2) ^ 132301 ∨ ¬Nat.Prime 5 := Or.inl h5
  have hc10 : (10 : ℕ) ^ 100000 ≤ (2 * 2) ^ 132301 ∨ ¬Nat.Prime 10 := Or.inr (by decide)
  have hc17 : ¬ ((17 : ℕ) ^ 100000 ≤ (2 * 2) ^ 132301 ∨ ¬Nat.Prime 17) := by
    simp only [not_or, not_not]
    exact ⟨h17, by decide⟩
  rw [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 5, 10} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({5, 10} : Finset ℕ)),
    Finset.sum_insert (by decide : (5 : ℕ) ∉ ({10} : Finset ℕ)),
    Finset.sum_singleton,
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({17} : Finset ℕ)),
    Finset.sum_singleton]
  simp only [hc1, hc2, hc5, hc10, hc17, if_true, if_false,
    ArithmeticFunction.vonMangoldt_apply_one]
  rw [ArithmeticFunction.vonMangoldt_apply_prime (by decide : Nat.Prime 2),
    ArithmeticFunction.vonMangoldt_apply_prime (by decide : Nat.Prime 5)]
  have h10 : ArithmeticFunction.vonMangoldt 10 = 0 := by
    rw [ArithmeticFunction.vonMangoldt_eq_zero_iff]
    decide
  rw [h10]
  norm_num
  have hlog : Real.log 5 < 3 * Real.log 2 := by
    have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 5) (by norm_num : (5 : ℝ) < 8)
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow] at h
    norm_num at h
    exact h
  linarith
