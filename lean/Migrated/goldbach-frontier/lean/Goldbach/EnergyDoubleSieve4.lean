import Goldbach.EnergyDoubleSieve4Analytic
import Goldbach.DoubleSieve4Certificate

namespace Goldbach

/-- **Theorem A at exponent 83/641:** every subset `A` of the exceptional set has `k`-fold additive energy at least
`|A|^{2k}·X^{−(83/641+ε)}`, using GRH. -/
theorem goldbach_energy_eighty_three_641sts : ds4_energy_target :=
  goldbach_energy_eighty_three_641sts_of_certificate dsTau4Minus dsTau4Plus ds4_certificate

theorem goldbach_energy_two_eighty_three_641sts (H : DirichletLZerosOnLine) (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X,
      (energy 2 A : ℝ) ≥ (A.card : ℝ) ^ 4 * (X : ℝ) ^ (-(ds4Theta + ε)) :=
  goldbach_energy_two_eighty_three_641sts_of goldbach_energy_eighty_three_641sts H ε hε

theorem goldbach_small_energy_eighty_three_641sts (H : DirichletLZerosOnLine) (k : ℕ) (hk : 1 ≤ k)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X, ∀ κ : ℝ, 0 ≤ κ →
      (energy k A : ℝ) ≤ κ * (A.card : ℝ) ^ k →
      (A.card : ℝ) ^ k ≤ κ * (X : ℝ) ^ (ds4Theta + ε) :=
  goldbach_small_energy_eighty_three_641sts_of goldbach_energy_eighty_three_641sts H k hk ε hε

end Goldbach
