import Goldbach.Main4
import Goldbach.Bogolyubov

/-!
# Goldbach.Main5: below the square root, under GRH alone

With the Balog–Szemerédi–Gowers theorem (`Goldbach.bsgStatement`) and a quasi-polynomial
Bogolyubov–Ruzsa theorem (`Goldbach.longProgressionStatement`) both formalized, the only
hypothesis left is the Riemann hypothesis for Dirichlet L-functions, in the form of the
statement `DirichletLZerosOnLine` of the vendored GRH proof.

**Theorem** (`goldbach_subroot_grh`).  There are `C, η > 0` such that for every `X ≥ 3` the number
of even `n ∈ [X, 2X]` that are not a sum of two primes is at most `C √X exp(-(log X)^η)`.

The same holds for differences `q − p` with `q ≤ 4X` (`goldbach_subroot_diff_grh`) and for the
even `n ∈ [X, 2X]` lacking either representation (`goldbach_subroot_both_grh`).
-/

namespace Goldbach

open Finset

/-- The additive-combinatorial input, now a theorem: a finite set of integers with additive
energy at least `|A|³ / K` has at least `H / K^c` elements on some arithmetic progression of `H`
terms, where `log |A| ≤ c (1 + log K)^c (1 + log H)`. -/
theorem denseProgressionFromEnergy : DenseProgressionFromEnergy :=
  denseProgressionFromEnergy_of_long bsgStatement longProgressionStatement

/-- **Below the square root, sums.**  Under the Riemann hypothesis for Dirichlet L-functions,
the number of even `n ∈ [X, 2X]` that are not a sum of two primes is at most
`C √X exp(-(log X)^η)`. -/
theorem goldbach_subroot_grh (H : DirichletLZerosOnLine) :
    ∃ (C η : ℝ), 0 < C ∧ 0 < η ∧ ∀ X : ℕ, 3 ≤ X →
      ((sumFailures X).card : ℝ) ≤ C * Real.sqrt X * Real.exp (-(Real.log X) ^ η) :=
  goldbach_subroot H denseProgressionFromEnergy

/-- **Below the square root, differences.**  Under the same hypothesis, the number of even
`n ∈ [X, 2X]` that are not a difference `q − p` of primes with `q ≤ 4X` is at most
`C √X exp(-(log X)^η)`. -/
theorem goldbach_subroot_diff_grh (H : DirichletLZerosOnLine) :
    ∃ (C η : ℝ), 0 < C ∧ 0 < η ∧ ∀ X : ℕ, 3 ≤ X →
      ((diffFailuresAt X).card : ℝ) ≤ C * Real.sqrt X * Real.exp (-(Real.log X) ^ η) :=
  goldbach_subroot_diff H denseProgressionFromEnergy

/-- **Both representations.**  Under the same hypothesis, all but `C √X exp(-(log X)^η)` even
`n ∈ [X, 2X]` are both a sum of two primes and a difference of two primes with the larger one
`≤ 4X`. -/
theorem goldbach_subroot_both_grh (H : DirichletLZerosOnLine) :
    ∃ (C η : ℝ), 0 < C ∧ 0 < η ∧ ∀ X : ℕ, 3 ≤ X →
      (((sumFailures X ∪ diffFailuresAt X).card : ℝ)) ≤
        C * Real.sqrt X * Real.exp (-(Real.log X) ^ η) :=
  goldbach_subroot_both H denseProgressionFromEnergy

end Goldbach
