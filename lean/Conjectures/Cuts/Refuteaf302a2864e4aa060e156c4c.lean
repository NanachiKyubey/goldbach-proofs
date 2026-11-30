import Mathlib

/-!
Refutation of L-twin-primes-cut-b9e8ff6fa575ddcc1f86c3d3.

The statement is
  ∀ (x1 x2 : ℕ), x1 ≤ x2 → x2 ≤ 1000000 →
    (x2 : ℝ) / (Real.log x2)^2 ≤ #{x5 ∈ Finset.Ioc x2 (2*x2) | x5.Prime ∧ (x5+2).Prime}

`x1` carries no information (only `x1 ≤ x2`), so the instance `x1 = x2 = 2` is admissible:
the window `(2, 4]` contains the single twin prime `3` (with `3 + 2 = 5`), so the right-hand
side is `1`, whereas `(2 : ℝ) / (log 2)^2 > 2` because `log 2 < 1`.
-/

theorem not_cut :
    ¬ (∀ (x1 x2 : ℕ), x1 ≤ x2 → x2 ≤ (1000000 : ℕ) →
      ↑x2 / Real.log ↑x2 ^ (2 : ℕ) ≤
        ↑{x5 ∈ Finset.Ioc x2 ((2 : ℕ) * x2) | Nat.Prime x5 ∧ Nat.Prime (x5 + (2 : ℕ))}.card) := by
  intro h
  have hcard :
      {x5 ∈ Finset.Ioc (2 : ℕ) ((2 : ℕ) * 2) | Nat.Prime x5 ∧ Nat.Prime (x5 + (2 : ℕ))} = {3} := by
    decide
  have h1 := h 2 2 (le_refl 2) (by norm_num)
  rw [hcard, Finset.card_singleton, Nat.cast_one] at h1
  have hlog0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog1 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    norm_num at this
    linarith
  have hsq : (Real.log 2) ^ (2 : ℕ) ≤ 1 := by
    have hnn : 0 ≤ Real.log 2 := le_of_lt hlog0
    nlinarith
  have hsqpos : 0 < (Real.log 2) ^ (2 : ℕ) := by positivity
  have h2 : (2 : ℝ) ≤ (Real.log 2) ^ (2 : ℕ) := by
    have hdiv := (div_le_iff₀ hsqpos).mp h1
    norm_num at hdiv
    linarith
  linarith

theorem Conjectures.Cuts.Refuteaf302a2864e4aa060e156c4c : ¬ (∀ (x1 x2 : ℕ), x1 ≤ x2 → x2 ≤ (1000000 : ℕ) → ↑x2 / Real.log ↑x2 ^ (2 : ℕ) ≤ ↑{x5 ∈ Finset.Ioc x2 ((2 : ℕ) * x2) | Nat.Prime x5 ∧ Nat.Prime (x5 + (2 : ℕ))}.card) := by
  first
  | exact not_cut
