import Mathlib
import Conjectures.TwinPrimes.WindowContamination

/-- Premise 1/2 of a cut of `L-twin-primes-cut-c28283b50da35ad955b86276`:
the contamination sum over the short window `X < n < 51X/50` of `Λ(n)Λ(n+2)` restricted to
non-twin-prime pairs, divided by `X`, is bounded by `C · log(2+X)^3 / √X` for a fixed `C > 0`.

The statement is exactly the accepted theorem
`Conjectures.TwinPrimes.WindowContamination` (lemma `L-twin-primes-window-contamination`,
adapted from that file), so the proof is a direct application of it; the `have`-bound
definitions of the task statement are definitionally equal to the `let`-bound ones there. -/
theorem Conjectures.Cuts.Taskf76533e76ad7e35326b45000 : (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.range ((2 : ℕ) * x1 + (1 : ℕ)) | x1 < x2 ∧ (50 : ℕ) * x2 < (51 : ℕ) * x1}; have x2 : ℕ → ℝ := fun (x2 : ℕ) => ArithmeticFunction.vonMangoldt x2 * ArithmeticFunction.vonMangoldt (x2 + (2 : ℕ)); have x3 : ℕ → ℝ := fun (x3 : ℕ) => {x4 ∈ x1 x3 | ¬(Nat.Prime x4 ∧ Nat.Prime (x4 + (2 : ℕ)))}.sum x2 / ↑x3; have x4 : ℕ → ℝ := fun (x4 : ℕ) => Real.log ((2 : ℝ) + ↑x4) ^ (3 : ℕ) / √↑x4; ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∀ (x6 : ℕ), (2 : ℕ) ≤ x6 → x3 x6 ≤ x5 * x4 x6) := by
  exact Conjectures.TwinPrimes.WindowContamination
