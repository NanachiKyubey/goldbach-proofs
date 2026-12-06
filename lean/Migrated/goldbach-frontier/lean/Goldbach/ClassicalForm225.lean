import Goldbach.ClassicalForm
import Goldbach.DoubleSieve6Compact225

namespace Goldbach

/-- Under Dirichlet GRH, the Goldbach exceptional set up to X has exponent at most 29/225. -/
theorem goldbach_exceptional_classical_29_225 (H : DirichletLZerosOnLine) :
    ∀ θ : ℝ, (29 / 225 : ℝ) < θ →
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → ((classicalFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ :=
  classical_bound_of_dyadic_bound (29 / 225) (by norm_num) (goldbach_exceptional_double_sieve6 H)

end Goldbach
