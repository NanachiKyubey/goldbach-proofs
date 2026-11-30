import Mathlib

/-!
Refutation of `L-twin-primes-cut-0b95d18b1ef74f3e81d45a41`.

The cut premise claims, for EVERY even `x1 ≥ 2`,
  x1 / (log x1)^2 ≤ #{x4 ∈ (x1, 2 x1] : x4, x4+2 both prime}.
At `x1 = 2` the right-hand side is `#{3} = 1` (4 is not prime, 5 is), while
`2 / (log 2)^2 > 2` because `0 < log 2 ≤ 1`.  So the universally quantified statement is
false as written.
-/

theorem neg_L_twin_primes_cut_0b95d18b1ef74f3e81d45a41 :
    ¬ (∀ (x1 : ℕ), Even x1 → (2 : ℕ) ≤ x1 →
        ↑x1 / Real.log ↑x1 ^ (2 : ℕ) ≤
          ↑{x4 ∈ Finset.Ioc x1 ((2 : ℕ) * x1) | Nat.Prime x4 ∧ Nat.Prime (x4 + (2 : ℕ))}.card) := by
  intro h
  have hcard : ({x4 ∈ Finset.Ioc (2 : ℕ) ((2 : ℕ) * (2 : ℕ)) |
      Nat.Prime x4 ∧ Nat.Prime (x4 + (2 : ℕ))} : Finset ℕ).card = 1 := by decide
  have hmain := h 2 (by decide) (le_refl 2)
  rw [hcard] at hmain
  have hlog_pos : (0 : ℝ) < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog_le : Real.log (2 : ℝ) ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := (2 : ℝ)) (by norm_num)
    linarith
  have hsq_pos : (0 : ℝ) < Real.log (2 : ℝ) ^ (2 : ℕ) := by positivity
  have hsq_le : Real.log (2 : ℝ) ^ (2 : ℕ) ≤ 1 := by
    have h0 : (0 : ℝ) ≤ Real.log (2 : ℝ) := le_of_lt hlog_pos
    nlinarith
  norm_num at hmain
  have hle : (2 : ℝ) ≤ Real.log (2 : ℝ) ^ (2 : ℕ) := (div_le_one hsq_pos).mp hmain
  linarith

theorem Conjectures.Cuts.Refuteacd2aafd6db5a35b5ed1d3eb : ¬ (∀ (x1 : ℕ), Even x1 → (2 : ℕ) ≤ x1 → ↑x1 / Real.log ↑x1 ^ (2 : ℕ) ≤ ↑{x4 ∈ Finset.Ioc x1 ((2 : ℕ) * x1) | Nat.Prime x4 ∧ Nat.Prime (x4 + (2 : ℕ))}.card) := by
  first
  | exact neg_L_twin_primes_cut_0b95d18b1ef74f3e81d45a41
