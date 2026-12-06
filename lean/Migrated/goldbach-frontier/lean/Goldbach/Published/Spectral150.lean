import GRHCompact
import Goldbach.Challenge
import Goldbach.ClassicalForm
import Goldbach.DoubleSieve7Data150Endpoint

/-!
# The `19/150` bound from one published hypothesis (Level 2)

Applies `Goldbach.goldbach_exceptional_double_sieve7_19_150` to
`LFunction_eq_zero_re : DirichletLZerosOnLine` from the vendored compact GRH proof (`Main`).
The only hypothesis left is `Goldbach.DS7.PublishedKloostermanBoundWith (1 / 2)`, a published
bound for sums of Kloosterman sums with Selberg's exponent. No stand-in axiom is declared.
-/

namespace Goldbach.Published

open Goldbach

/-- For every `θ > 19/150`, at most `C·X^θ` even `n ∈ [X, 2X]` are not sums of two primes,
given the published Kloosterman bound. -/
theorem goldbach_nineteen_150ths_of_published_bound
    (hP : Goldbach.DS7.PublishedKloostermanBoundWith (1 / 2)) :
    ∀ θ : ℝ, (19 / 150 : ℝ) < θ →
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ :=
  fun θ hθ => Goldbach.goldbach_exceptional_double_sieve7_19_150 hP LFunction_eq_zero_re θ hθ

/-- The same bound for the classical exceptional set: even `n` with `4 ≤ n ≤ X` that are not
sums of two primes. -/
theorem goldbach_classical_nineteen_150ths_of_published_bound
    (hP : Goldbach.DS7.PublishedKloostermanBoundWith (1 / 2)) :
    ∀ θ : ℝ, (19 / 150 : ℝ) < θ →
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → ((classicalFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ :=
  Goldbach.classical_bound_of_dyadic_bound (19 / 150) (by norm_num)
    (goldbach_nineteen_150ths_of_published_bound hP)

/-- The two Level-2 statements of `Goldbach.Challenge` with Dirichlet GRH discharged. -/
theorem level2_checked :
    Goldbach.Challenge.goldbach_nineteen_150ths_of_published_bound_stmt ∧
    Goldbach.Challenge.goldbach_classical_nineteen_150ths_of_published_bound_stmt :=
  ⟨goldbach_nineteen_150ths_of_published_bound,
    goldbach_classical_nineteen_150ths_of_published_bound⟩

end Goldbach.Published
