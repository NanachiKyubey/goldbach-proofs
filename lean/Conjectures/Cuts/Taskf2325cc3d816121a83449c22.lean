import Mathlib

/-- Under the small-prime hypothesis the size restriction in the inner divisor sum is vacuous:
every prime divisor `d` of `x4 ^ 2 + 1` satisfies `d ^ 100000 ≤ x4 ^ 132301 ≤ (2 * x1) ^ 132301`,
and every non-prime divisor trivially passes the `¬ Nat.Prime` branch. Hence the restricted sum
is the full divisor sum `∑ d ∈ (x4 ^ 2 + 1).divisors, Λ d = log (x4 ^ 2 + 1)`. -/
private theorem inner_eq (x1 x4 : ℕ) (hx4 : x4 ≤ (2 : ℕ) * x1)
    (h : ∀ x5 : ℕ, Nat.Prime x5 → x5 ∣ x4 ^ (2 : ℕ) + (1 : ℕ) →
      x5 ^ (100000 : ℕ) ≤ x4 ^ (132301 : ℕ)) :
    (∑ x5 ∈ (x4 ^ (2 : ℕ) + (1 : ℕ)).divisors with
        x5 ^ (100000 : ℕ) ≤ ((2 : ℕ) * x1) ^ (132301 : ℕ) ∨ ¬Nat.Prime x5,
      ArithmeticFunction.vonMangoldt x5) =
      Real.log ((x4 ^ (2 : ℕ) + (1 : ℕ) : ℕ) : ℝ) := by
  have hfilter : ((x4 ^ (2 : ℕ) + (1 : ℕ)).divisors).filter
      (fun x5 => x5 ^ (100000 : ℕ) ≤ ((2 : ℕ) * x1) ^ (132301 : ℕ) ∨ ¬Nat.Prime x5) =
      (x4 ^ (2 : ℕ) + (1 : ℕ)).divisors := by
    apply Finset.filter_true_of_mem
    intro d hd
    by_cases hp : Nat.Prime d
    · left
      have hdvd : d ∣ x4 ^ (2 : ℕ) + (1 : ℕ) :=
        (Nat.mem_divisors.mp hd).1
      exact le_trans (h d hp hdvd) (Nat.pow_le_pow_left hx4 _)
    · exact Or.inr hp
  rw [hfilter]
  exact ArithmeticFunction.vonMangoldt_sum

theorem Conjectures.Cuts.Taskf2325cc3d816121a83449c22 :
    ∀ (x1 : ℕ), (1 : ℕ) ≤ x1 → (∀ x3 ∈ Finset.Ioc x1 ((2 : ℕ) * x1), ∀ (x5 : ℕ), Nat.Prime x5 → x5 ∣ x3 ^ (2 : ℕ) + (1 : ℕ) → x5 ^ (100000 : ℕ) ≤ x3 ^ (132301 : ℕ)) → (2 : ℝ) * ↑x1 * Real.log ↑x1 ≤ ∑ x4 ∈ Finset.Ioc x1 ((2 : ℕ) * x1), ∑ x5 ∈ (x4 ^ (2 : ℕ) + (1 : ℕ)).divisors with x5 ^ (100000 : ℕ) ≤ ((2 : ℕ) * x1) ^ (132301 : ℕ) ∨ ¬Nat.Prime x5, ArithmeticFunction.vonMangoldt x5 := by
  intro x1 hx1 h
  classical
  have hcard : (Finset.Ioc x1 ((2 : ℕ) * x1)).card = x1 := by
    rw [Nat.card_Ioc]; omega
  calc (2 : ℝ) * ↑x1 * Real.log ↑x1
      = ∑ _x4 ∈ Finset.Ioc x1 ((2 : ℕ) * x1), (2 : ℝ) * Real.log (x1 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
    _ ≤ ∑ x4 ∈ Finset.Ioc x1 ((2 : ℕ) * x1),
          ∑ x5 ∈ (x4 ^ (2 : ℕ) + (1 : ℕ)).divisors with
            x5 ^ (100000 : ℕ) ≤ ((2 : ℕ) * x1) ^ (132301 : ℕ) ∨ ¬Nat.Prime x5,
            ArithmeticFunction.vonMangoldt x5 := by
          apply Finset.sum_le_sum
          intro x4 hx4
          rw [inner_eq x1 x4 (Finset.mem_Ioc.mp hx4).2 (h x4 hx4)]
          have hlt : x1 < x4 := (Finset.mem_Ioc.mp hx4).1
          have hx4nat : 0 < x4 := by omega
          have hle1 : Real.log (x1 : ℝ) ≤ Real.log (x4 : ℝ) :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < x1)) (by exact_mod_cast hlt.le)
          have hle2 : Real.log ((x4 ^ (2 : ℕ) : ℕ) : ℝ) ≤
              Real.log ((x4 ^ (2 : ℕ) + (1 : ℕ) : ℕ) : ℝ) :=
            Real.log_le_log (by exact_mod_cast (Nat.pow_pos hx4nat))
              (by exact_mod_cast Nat.le_succ _)
          have hpow : Real.log ((x4 ^ (2 : ℕ) : ℕ) : ℝ) = 2 * Real.log (x4 : ℝ) := by
            rw [Nat.cast_pow]; exact Real.log_pow _ _
          linarith
