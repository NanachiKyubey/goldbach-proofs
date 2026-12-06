import Goldbach.DoubleSieve5TypeI2Grid
import Goldbach.DoubleSieve6Analytic
import Goldbach.DoubleSieve6Certificate

/-! The DS6 exceptional-set and energy bounds at the compact225 cutoff. -/

namespace Goldbach

private theorem compact225_cutoff :
    (DS6.Finite.compact225.exponent : ℝ) = (29 / 225 : ℝ) := by
  norm_num [DS6.Finite.compact225]

section

variable (hcert : DS6.Compact225Certificate)
include hcert

/-- The compact225 exceptional exponent under Dirichlet GRH and its finite certificate. -/
theorem goldbach_exceptional_double_sieve6_29_225
    (H : DirichletLZerosOnLine) (θ : ℝ) (hθ : (29 / 225 : ℝ) < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ :=
  ds6_target_of_certificate ds5_typeI2_grid hcert H θ (by simpa only [compact225_cutoff] using hθ)

/-- Hereditary additive energy at the compact225 cutoff. -/
theorem goldbach_energy_double_sieve6_29_225 (H : DirichletLZerosOnLine)
    (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X,
      (energy k A : ℝ) ≥ (A.card : ℝ) ^ (2 * k) * (X : ℝ) ^ (-((29 / 225 : ℝ) + ε)) := by
  simpa only [compact225_cutoff] using ds6_energy_of_certificate hcert H k hk ε hε

/-- The two-fold additive energy at the compact225 cutoff. -/
theorem goldbach_energy_two_double_sieve6_29_225 (H : DirichletLZerosOnLine)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X,
      (energy 2 A : ℝ) ≥ (A.card : ℝ) ^ 4 * (X : ℝ) ^ (-((29 / 225 : ℝ) + ε)) := by
  simpa only [compact225_cutoff] using ds6_energy_two_of_certificate hcert H ε hε

/-- The small-energy corollary at the compact225 cutoff. -/
theorem goldbach_small_energy_double_sieve6_29_225 (H : DirichletLZerosOnLine)
    (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X, ∀ κ : ℝ, 0 ≤ κ →
      (energy k A : ℝ) ≤ κ * (A.card : ℝ) ^ k →
      (A.card : ℝ) ^ k ≤ κ * (X : ℝ) ^ ((29 / 225 : ℝ) + ε) := by
  simpa only [compact225_cutoff] using ds6_small_energy_of_certificate hcert H k hk ε hε

end

end Goldbach
