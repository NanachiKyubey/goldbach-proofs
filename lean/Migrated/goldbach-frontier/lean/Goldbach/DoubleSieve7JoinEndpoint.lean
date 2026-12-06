import Goldbach.DoubleSieve7Grid
import Goldbach.DoubleSieve7Join

/-! Apply the proved spectral grid estimate to a quarter-valid certificate. -/

namespace Goldbach

theorem goldbach_exceptional_double_sieve7_of_certificate
    (hP : DS7.PublishedKloostermanBoundWith (1 / 2)) (H : DirichletLZerosOnLine)
    {w : DS6.Witness} (hCert : DS7.Certificate w) (θ : ℝ) (hθ : (w.exponent : ℝ) < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ :=
  DS7.target_of_certificate ds7_typeI2_grid hP H hCert θ hθ

end Goldbach
