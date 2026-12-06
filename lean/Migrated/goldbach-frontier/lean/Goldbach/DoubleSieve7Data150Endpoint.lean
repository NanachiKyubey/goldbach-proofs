import Goldbach.DoubleSieve7Data150Certificate
import Goldbach.DoubleSieve7JoinEndpoint

namespace Goldbach

theorem goldbach_exceptional_double_sieve7_19_150
    (hP : DS7.PublishedKloostermanBoundWith (1 / 2)) (H : DirichletLZerosOnLine)
    (θ : ℝ) (hθ : (19 / 150 : ℝ) < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ := by
  apply goldbach_exceptional_double_sieve7_of_certificate hP H DS7.Finite.small150_certificate θ
  simpa only [DS7.Finite.small150_exponent, Rat.cast_div, Rat.cast_ofNat] using hθ

end Goldbach
