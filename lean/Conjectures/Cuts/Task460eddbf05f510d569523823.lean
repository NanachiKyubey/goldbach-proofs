import Mathlib
import Conjectures.TwinPrimes.WindowContamination

/-- Premise 3/3 of a cut of `L-twin-primes-cut-c28283b50da35ad955b86276`:
the contamination sum over the short window `X < n < 51X/50` of `Λ(n)Λ(n+2)` restricted to
pairs that are not twin primes, divided by `X`, is bounded by `C · log(2+X)^3 / √X` for a
fixed `C > 0`.

The statement is exactly the accepted theorem `Conjectures.TwinPrimes.WindowContamination`
(lemma `L-twin-primes-window-contamination`): the inline window set, the filtered sum, the
cast of `x2` and the error term `log(2+x2)^3 / √x2` are definitionally equal to the
`let`-bound ones there, so the proof is a direct application of it.  That module proves the
bound by counting proper prime powers (`Ξ n = Λ(n)Λ(n+2) ≠ 0` with `n`, `n+2` not both prime
forces one of them to be a proper prime power, and there are `≤ 3√Y log(2+Y)` of those up
to `Y`), so no hypothesis on the twin-prime correlation itself is used. -/
theorem Conjectures.Cuts.Task460eddbf05f510d569523823 :
    ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℕ), (2 : ℕ) ≤ x2 → (∑ x4 ∈ {x4 ∈ Finset.range ((2 : ℕ) * x2 + (1 : ℕ)) | x2 < x4 ∧ (50 : ℕ) * x4 < (51 : ℕ) * x2} with ¬(Nat.Prime x4 ∧ Nat.Prime (x4 + (2 : ℕ))), ArithmeticFunction.vonMangoldt x4 * ArithmeticFunction.vonMangoldt (x4 + (2 : ℕ))) / ↑x2 ≤ x1 * (Real.log ((2 : ℝ) + ↑x2) ^ (3 : ℕ) / √↑x2) := by
  exact Conjectures.TwinPrimes.WindowContamination
