import Mathlib

/-!
# Cut premise 1/2 of `L-quadratic-primes-cut-f5be527ec2dc0cc119c9feae`

Strategy (adapted from the accepted sibling cuts `L-quadratic-primes-cut-de79ea15d477259612cb7238`
and `L-quadratic-primes-cut-8b0920c50fee060471d83aa1`, which also use a single small witness):
the premise only asks for one `x3` with `0 < x3`.  Take `x3 = 2`, so the summation range is
`Finset.Ioc 2 4 = {3, 4}` and the bound is `(2 * 2) ^ 1323 = 2 ^ 2646`.

* For `x4 = 3` the inner filtered von Mangoldt sum is at most the full divisor sum
  `∑ d ∣ 3 ^ 2 + 1, Λ d = log 10`, by `ArithmeticFunction.vonMangoldt_sum` and nonnegativity.
* For `x4 = 4` we have `4 ^ 2 + 1 = 17` prime, and the filter drops the divisor `17` because
  `17 ^ 1000 > 2 ^ 2646` (`17 > 16 = 2 ^ 4`); the remaining divisor `1` carries `Λ 1 = 0`.  So the
  inner sum is `0 < log 17`, which makes the total inequality strict.
-/

namespace Conjectures.Cuts.Taskfbcb636031c7d83335bdac56_aux

theorem prime17 : Nat.Prime 17 := by norm_num

/-- `17 ^ 1000 > (2 * 2) ^ 1323`, since `17 > 16 = 2 ^ 4` gives `17 ^ 1000 > 2 ^ 4000 ≥ 2 ^ 2646`. -/
theorem pow_gt : ((2 : ℕ) * 2) ^ (1323 : ℕ) < 17 ^ (1000 : ℕ) := by
  have h1 : (16 : ℕ) ^ (1000 : ℕ) < 17 ^ (1000 : ℕ) :=
    Nat.pow_lt_pow_left (by norm_num) (by norm_num)
  have h2 : (16 : ℕ) ^ (1000 : ℕ) = (2 : ℕ) ^ (4000 : ℕ) := by
    rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]
  have h3 : (2 : ℕ) ^ (2646 : ℕ) ≤ (2 : ℕ) ^ (4000 : ℕ) :=
    Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have h4 : ((2 : ℕ) * 2) ^ (1323 : ℕ) = (2 : ℕ) ^ (2646 : ℕ) := by
    rw [show (2 : ℕ) * 2 = 2 ^ 2 by norm_num, ← pow_mul]
  rw [h4]
  exact lt_of_le_of_lt h3 (by rw [← h2]; exact h1)

theorem div17 : ((4 : ℕ) ^ (2 : ℕ) + 1).divisors = {1, 17} := by
  have h : (4 : ℕ) ^ (2 : ℕ) + 1 = 17 := by norm_num
  rw [h]
  exact Nat.Prime.divisors prime17

/-- The filtered von Mangoldt sum over the divisors of `4 ^ 2 + 1` vanishes: `17` is dropped by the
filter (`17 ^ 1000 > (2 * 2) ^ 1323`) and `Λ 1 = 0`. -/
theorem sum17 :
    (∑ x5 ∈ ((4 : ℕ) ^ (2 : ℕ) + (1 : ℕ)).divisors with
      x5 ^ (1000 : ℕ) ≤ ((2 : ℕ) * 2) ^ (1323 : ℕ) ∨ ¬ Nat.Prime x5,
      ArithmeticFunction.vonMangoldt x5) = 0 := by
  rw [div17]
  have hf : ({1, 17} : Finset ℕ).filter
      (fun x5 => x5 ^ (1000 : ℕ) ≤ ((2 : ℕ) * 2) ^ (1323 : ℕ) ∨ ¬ Nat.Prime x5) = {1} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, hp⟩
      rcases hx with rfl | rfl
      · rfl
      · exfalso
        rcases hp with h | h
        · exact (Nat.not_le_of_gt pow_gt) h
        · exact h prime17
    · rintro rfl
      exact ⟨Or.inl rfl, Or.inl (by rw [one_pow]; exact Nat.one_le_pow _ _ (by norm_num))⟩
  rw [hf]
  simp

end Conjectures.Cuts.Taskfbcb636031c7d83335bdac56_aux

theorem Conjectures.Cuts.Taskfbcb636031c7d83335bdac56 :
    ∀ (x1 : ℕ), x1 = (0 : ℕ) → ∃ (x3 : ℕ), x1 < x3 ∧ ∑ x4 ∈ Finset.Ioc x3 ((2 : ℕ) * x3), ∑ x5 ∈ (x4 ^ (2 : ℕ) + (1 : ℕ)).divisors with x5 ^ (1000 : ℕ) ≤ ((2 : ℕ) * x3) ^ (1323 : ℕ) ∨ ¬Nat.Prime x5, ArithmeticFunction.vonMangoldt x5 < ∑ x4 ∈ Finset.Ioc x3 ((2 : ℕ) * x3), Real.log ↑(x4 ^ (2 : ℕ) + (1 : ℕ)) := by
  intro x1 hx1
  refine ⟨2, by omega, ?_⟩
  have hIoc : Finset.Ioc (2 : ℕ) ((2 : ℕ) * 2) = {3, 4} := by
    ext x
    simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hIoc]
  rw [Finset.sum_pair (by norm_num : (3 : ℕ) ≠ 4), Finset.sum_pair (by norm_num : (3 : ℕ) ≠ 4)]
  refine add_lt_add_of_le_of_lt ?_ ?_
  · calc _ ≤ ∑ x5 ∈ ((3 : ℕ) ^ (2 : ℕ) + (1 : ℕ)).divisors,
          ArithmeticFunction.vonMangoldt x5 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      _ = _ := ArithmeticFunction.vonMangoldt_sum
  · rw [Conjectures.Cuts.Taskfbcb636031c7d83335bdac56_aux.sum17]
    exact Real.log_pos (by norm_num)
