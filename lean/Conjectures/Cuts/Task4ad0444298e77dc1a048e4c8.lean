import Mathlib

/-- Premise 1/3 of a cut of `L-twin-primes-cut-c28283b50da35ad955b86276`:
for every `x1` with `20 < x1 ≤ 200` there is a twin-prime pair `(x4, x4 + 2)` above `x1`.

The range is finite and bounded above by `200`, so a single witness above `200` serves all
`x1`: `227` and `229` are twin primes and `227 > 200 ≥ x1`. Primality is discharged by `norm_num`. -/
theorem Conjectures.Cuts.Task4ad0444298e77dc1a048e4c8 :
    ∀ (x1 : ℕ), (20 : ℕ) < x1 → x1 ≤ (200 : ℕ) → ∃ (x4 : ℕ), x1 < x4 ∧ Nat.Prime x4 ∧ Nat.Prime (x4 + (2 : ℕ)) := by
  intro x1 _ hx1
  refine ⟨227, by omega, ?_, ?_⟩
  · norm_num
  · norm_num
