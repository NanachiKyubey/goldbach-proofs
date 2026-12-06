import Goldbach.DoubleSieve6
import Goldbach.DoubleSieve6Data225Certificate

/-! The DS6 exceptional-set and energy bounds at 29/225 under Dirichlet GRH, with the compact225
finite certificate discharged by `DS6.Finite.compact225_certificate`. -/

namespace Goldbach

/-- Under Dirichlet GRH the Goldbach exceptional set has exponent at most 29/225. -/
theorem goldbach_exceptional_double_sieve6 (H : DirichletLZerosOnLine) :
    ∀ θ : ℝ, (29 / 225 : ℝ) < θ →
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ :=
  fun θ hθ => goldbach_exceptional_double_sieve6_29_225 DS6.Finite.compact225_certificate H θ hθ

/-- Hereditary additive energy of every order at the cutoff 29/225. -/
theorem goldbach_energy_twenty_nine_225ths (H : DirichletLZerosOnLine)
    (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X,
      (energy k A : ℝ) ≥ (A.card : ℝ) ^ (2 * k) * (X : ℝ) ^ (-((29 / 225 : ℝ) + ε)) :=
  goldbach_energy_double_sieve6_29_225 DS6.Finite.compact225_certificate H k hk ε hε

/-- The two-fold additive energy at the cutoff 29/225. -/
theorem goldbach_energy_two_twenty_nine_225ths (H : DirichletLZerosOnLine)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X,
      (energy 2 A : ℝ) ≥ (A.card : ℝ) ^ 4 * (X : ℝ) ^ (-((29 / 225 : ℝ) + ε)) :=
  goldbach_energy_two_double_sieve6_29_225 DS6.Finite.compact225_certificate H ε hε

/-- The small-energy corollary at the cutoff 29/225. -/
theorem goldbach_small_energy_twenty_nine_225ths (H : DirichletLZerosOnLine)
    (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X, ∀ κ : ℝ, 0 ≤ κ →
      (energy k A : ℝ) ≤ κ * (A.card : ℝ) ^ k →
      (A.card : ℝ) ^ k ≤ κ * (X : ℝ) ^ ((29 / 225 : ℝ) + ε) :=
  goldbach_small_energy_double_sieve6_29_225 DS6.Finite.compact225_certificate H k hk ε hε

end Goldbach
