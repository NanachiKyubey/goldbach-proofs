import Mathlib

/-- Premise 1/2 of a cut of `L-quadratic-primes-cut-979e357b506d1cad2ed9af16`
(adapted from the sibling proof of `Conjectures.Cuts.Task366594d946e825523b3e24e5`).

The cut restricts the universally quantified `x2` to `x2 ≤ 1000` while leaving the
existential threshold `x1` free below it.  Taking `x1 = 1001` makes the two side
conditions `x1 ≤ x2` and `x2 ≤ 1000` incompatible, so the doubly summed
factorization-log estimate is vacuous and the statement holds as quantified. -/
theorem Conjectures.Cuts.Taskc5eb082211120b1b92a430da :
    ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → x2 ≤ (1000 : ℕ) → ∑ x5 ∈ Finset.Ioc x2 ((2 : ℕ) * x2), ∑ x6 ∈ (x5 ^ (2 : ℕ) + (1 : ℕ)).primeFactors with x2 < x6 ∧ x6 ^ (100000 : ℕ) ≤ x5 ^ (132301 : ℕ) ∧ x6 ^ (20 : ℕ) ≤ x5 ^ (23 : ℕ), ↑((x5 ^ (2 : ℕ) + (1 : ℕ)).factorization x6) * Real.log ↑x6 ≤ (46 / 100 : ℝ) * ↑x2 * Real.log ↑x2 := by
  refine ⟨1001, fun x2 hx1 hx2 => ?_⟩
  omega
