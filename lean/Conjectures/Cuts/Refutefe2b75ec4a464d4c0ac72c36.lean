import Mathlib

/-- Refutation of `L-twin-primes-cut-7e5619fbf550bab5b5ab448d`.

The cut claims that for every `x1 ≥ 2` the number of twin pairs in the dyadic interval
`(x1, 2*x1]` is at least `2 * x1 / (log x1)^2`.  This is false already at `x1 = 2`:
the interval `(2, 4]` contains the single twin pair `3, 5`, so the count is `1`,
whereas `2 * 2 / (log 2)^2 > 4 > 1` because `0 < log 2 < 1`.

(Asymptotically the count is `2 C₂ x / (log x)^2` with `2 C₂ ≈ 1.3203 < 2`, so the
constant `2` is also too large for large `x`; the small case already refutes the
universally quantified statement.) -/
theorem refutes_twin_cut :
    ¬ (∀ (x1 : ℕ), (2 : ℕ) ≤ x1 →
        (2 : ℝ) * (↑x1 / Real.log ↑x1 ^ (2 : ℕ)) ≤
          ↑{x3 ∈ Finset.Ioc x1 ((2 : ℕ) * x1) | Nat.Prime x3 ∧ Nat.Prime (x3 + (2 : ℕ))}.card) := by
  intro h
  have h2 := h 2 (by decide)
  -- the twin-pair count in `(2, 4]` is `1`
  have hcard : {x3 ∈ Finset.Ioc (2 : ℕ) ((2 : ℕ) * 2) |
      Nat.Prime x3 ∧ Nat.Prime (x3 + (2 : ℕ))}.card = 1 := by decide
  rw [hcard] at h2
  -- the claimed lower bound at `x1 = 2` exceeds `1`
  have hlog0 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog1 : Real.log (2 : ℝ) < 1 := by linarith [Real.log_two_lt_d9]
  have hL : 0 < Real.log (2 : ℝ) ^ (2 : ℕ) := pow_pos hlog0 2
  have hL1 : Real.log (2 : ℝ) ^ (2 : ℕ) ≤ 1 := by
    rw [pow_two]; nlinarith
  have hlt : (1 : ℝ) < (2 : ℝ) * ((2 : ℝ) / Real.log (2 : ℝ) ^ (2 : ℕ)) := by
    have hrew : (2 : ℝ) * ((2 : ℝ) / Real.log (2 : ℝ) ^ (2 : ℕ)) =
        4 / Real.log (2 : ℝ) ^ (2 : ℕ) := by ring
    rw [hrew, lt_div_iff₀ hL]
    linarith
  norm_num at h2
  linarith

theorem Conjectures.Cuts.Refutefe2b75ec4a464d4c0ac72c36 : ¬ (∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → (2 : ℝ) * (↑x1 / Real.log ↑x1 ^ (2 : ℕ)) ≤ ↑{x3 ∈ Finset.Ioc x1 ((2 : ℕ) * x1) | Nat.Prime x3 ∧ Nat.Prime (x3 + (2 : ℕ))}.card) := by
  first
  | exact refutes_twin_cut
