import GRHCompact
import Goldbach.SieveRange3
import Goldbach.SieveRange4
import Goldbach.EnergySeventh
import Goldbach.EnergySeventhChecks

/-!
# Two earlier milestones: the exponents `23/160` and `1/7`

These six statements were kernel-checked in the development tree. They are kept here with their
proofs but are not part of the default build of this repository: several of their certificate
modules need 15 to 29 GB of memory each. The `29/225` theorem of `Goldbach.Unconditional`
supersedes all of them. See `lean/heavy/README.md`.
-/

namespace Goldbach.Unconditional

open Goldbach Finset

/-- `#sumFailures X ≪_θ X^θ` for every `θ > 23/160 = 0.14375`. -/
theorem goldbach_unconditional_sieve_weights_23_160 (θ : ℝ) (hθ : (23 / 160 : ℝ) < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ :=
  Goldbach.goldbach_exceptional_sieve_weights LFunction_eq_zero_re θ hθ

theorem goldbach_unconditional_seventh :
    ∀ θ : ℝ, (1 / 7 : ℝ) < θ →
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ :=
  Goldbach.goldbach_exceptional_sieve_weights_seventh LFunction_eq_zero_re

theorem goldbach_unconditional_energy_seventh :
    ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε →
      ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X,
        (energy k A : ℝ) ≥ (A.card : ℝ) ^ (2 * k) * (X : ℝ) ^ (-((1 / 7 : ℝ) + ε)) :=
  Goldbach.goldbach_energy_seventh LFunction_eq_zero_re

theorem goldbach_unconditional_energy_two_seventh (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X,
      (energy 2 A : ℝ) ≥ (A.card : ℝ) ^ 4 * (X : ℝ) ^ (-(1 / 7 + ε)) :=
  Goldbach.goldbach_energy_two_seventh LFunction_eq_zero_re ε hε

theorem goldbach_unconditional_exceptional_seventh_of_energy (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ((sumFailures X).card : ℝ) ≤ (X : ℝ) ^ (1 / 7 + ε) :=
  Goldbach.goldbach_exceptional_seventh_of_energy LFunction_eq_zero_re ε hε

theorem goldbach_unconditional_small_energy_seventh (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X, ∀ κ : ℝ, 0 ≤ κ →
      (energy k A : ℝ) ≤ κ * (A.card : ℝ) ^ k →
      (A.card : ℝ) ^ k ≤ κ * (X : ℝ) ^ (1 / 7 + ε) :=
  Goldbach.goldbach_small_energy_seventh LFunction_eq_zero_re k hk ε hε

end Goldbach.Unconditional
