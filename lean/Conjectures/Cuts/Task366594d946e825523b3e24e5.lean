import Mathlib

/-- Premise 1/2 of a cut of `L-quadratic-primes-cut-c411c3e808ffb8a90900ac1c`.

The cut restricts the universally quantified `x2` to `x2 ≤ 1000` while keeping the
existential threshold `x1` below it.  Taking `x1 = 1001` makes the two side conditions
`x1 ≤ x2` and `x2 ≤ 1000` incompatible, so the summand estimate is vacuous and the
statement holds as quantified. -/
theorem Conjectures.Cuts.Task366594d946e825523b3e24e5 :
    ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → x2 ≤ (1000 : ℕ) → ∑ x5 ∈ Finset.Ioc x2 ((2 : ℕ) * x2), ∑ x6 ∈ (x5 ^ (2 : ℕ) + (1 : ℕ)).primeFactors with x2 < x6 ∧ x6 ^ (100000 : ℕ) ≤ x5 ^ (132301 : ℕ) ∧ x6 ^ (20 : ℕ) ≤ x5 ^ (23 : ℕ), Real.log ↑x6 ≤ (459 / 1000 : ℝ) * ↑x2 * Real.log ↑x2 := by
  refine ⟨1001, fun x2 hx1 hx2 => ?_⟩
  omega
