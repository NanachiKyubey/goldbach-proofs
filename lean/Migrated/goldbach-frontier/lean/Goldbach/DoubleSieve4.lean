import Goldbach.DoubleSieve4Analytic
import Goldbach.DoubleSieve4Certificate
import Goldbach.EnergyDoubleSieve4

/-! The checked DS4 exceptional exponent and its companion energy theorems. -/

namespace Goldbach

/-- **The double-sieve exceptional exponent at 83/641.** Under `DirichletLZerosOnLine`, for every `θ > 83/641`, the number
of even `n ∈ [X, 2X]` that are not a sum of two primes is at most `C·X^θ`. -/
theorem goldbach_exceptional_double_sieve4 (H : DirichletLZerosOnLine) (θ : ℝ) (hθ : (83 / 641 : ℝ) < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ :=
  goldbach_exceptional_double_sieve4_of_certificate dsTau4Minus dsTau4Plus ds4_certificate H θ
    (by simpa [ds4Theta] using hθ)

end Goldbach
