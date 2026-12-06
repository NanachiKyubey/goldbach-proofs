import GRHCompact
import Goldbach.DoubleSieve
import Goldbach.EnergyDoubleSieve
import Goldbach.DoubleSieve2
import Goldbach.EnergyDoubleSieve2
import Goldbach.FewPairsDS2
import Goldbach.DoubleSieve3
import Goldbach.EnergyDoubleSieve3
import Goldbach.FewPairsDS3
import Goldbach.DoubleSieve4
import Goldbach.EnergyDoubleSieve4
import Goldbach.FewPairsDS4
import Goldbach.DoubleSieve6Compact225
import Goldbach.ClassicalForm225

/-!
# Unconditional double-sieve theorems (`2/15` through `29/225`)

Applies each conditional theorem in the `2/15`, `11/84`, `17/131`, `83/641`, and `29/225`
hierarchy directly to `LFunction_eq_zero_re : DirichletLZerosOnLine` from `Main`.
No stand-in axiom is declared.
-/

namespace Goldbach.Unconditional

open Goldbach Finset

/-! ## Exponent `2/15` (DoubleSieve) -/

theorem goldbach_unconditional_double_sieve :
    ∀ θ : ℝ, (2 / 15 : ℝ) < θ →
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ :=
  Goldbach.goldbach_exceptional_double_sieve LFunction_eq_zero_re

theorem goldbach_unconditional_energy_two_fifteenths :
    ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε →
      ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X,
        (energy k A : ℝ) ≥ (A.card : ℝ) ^ (2 * k) * (X : ℝ) ^ (-((2 / 15 : ℝ) + ε)) :=
  Goldbach.goldbach_energy_two_fifteenths LFunction_eq_zero_re

theorem goldbach_unconditional_energy_two_two_fifteenths (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X,
      (energy 2 A : ℝ) ≥ (A.card : ℝ) ^ 4 * (X : ℝ) ^ (-(2 / 15 + ε)) :=
  Goldbach.goldbach_energy_two_two_fifteenths LFunction_eq_zero_re ε hε

theorem goldbach_unconditional_exceptional_two_fifteenths_of_energy (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ((sumFailures X).card : ℝ) ≤ (X : ℝ) ^ (2 / 15 + ε) :=
  Goldbach.goldbach_exceptional_two_fifteenths_of_energy LFunction_eq_zero_re ε hε

theorem goldbach_unconditional_small_energy_two_fifteenths (k : ℕ) (hk : 1 ≤ k)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X, ∀ κ : ℝ, 0 ≤ κ →
      (energy k A : ℝ) ≤ κ * (A.card : ℝ) ^ k →
      (A.card : ℝ) ^ k ≤ κ * (X : ℝ) ^ (2 / 15 + ε) :=
  Goldbach.goldbach_small_energy_two_fifteenths LFunction_eq_zero_re k hk ε hε

/-! ## Exponent `11/84` (DoubleSieve2) -/

theorem goldbach_unconditional_eleven_84ths :
    ∀ θ : ℝ, (11 / 84 : ℝ) < θ →
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ :=
  Goldbach.goldbach_exceptional_double_sieve2 LFunction_eq_zero_re

theorem goldbach_unconditional_energy_eleven_84ths :
    ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε →
      ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X,
        (energy k A : ℝ) ≥ (A.card : ℝ) ^ (2 * k) * (X : ℝ) ^ (-((11 / 84 : ℝ) + ε)) :=
  Goldbach.goldbach_energy_eleven_84ths LFunction_eq_zero_re

theorem goldbach_unconditional_energy_two_eleven_84ths (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X,
      (energy 2 A : ℝ) ≥ (A.card : ℝ) ^ 4 * (X : ℝ) ^ (-((11 / 84 : ℝ) + ε)) :=
  Goldbach.goldbach_energy_two_eleven_84ths LFunction_eq_zero_re ε hε

theorem goldbach_unconditional_exceptional_eleven_84ths_of_energy (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ((sumFailures X).card : ℝ) ≤ (X : ℝ) ^ ((11 / 84 : ℝ) + ε) :=
  Goldbach.goldbach_exceptional_eleven_84ths_of_energy_of
    Goldbach.goldbach_energy_eleven_84ths LFunction_eq_zero_re ε hε

theorem goldbach_unconditional_small_energy_eleven_84ths (k : ℕ) (hk : 1 ≤ k)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X, ∀ κ : ℝ, 0 ≤ κ →
      (energy k A : ℝ) ≤ κ * (A.card : ℝ) ^ k →
      (A.card : ℝ) ^ k ≤ κ * (X : ℝ) ^ ((11 / 84 : ℝ) + ε) :=
  Goldbach.goldbach_small_energy_eleven_84ths LFunction_eq_zero_re k hk ε hε

theorem goldbach_unconditional_few_pairs_eleven_84ths :
    ∀ θ : ℝ, (11 / 84 : ℝ) < θ →
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
        (((Finset.Icc X (2 * X)).filter fun n =>
          Even n ∧ (primePairs n : ℝ) < (1 / 192000 : ℝ) * (n : ℝ) / Real.log n ^ 2).card : ℝ)
          ≤ C * (X : ℝ) ^ θ :=
  Goldbach.goldbach_few_pairs_eleven_84ths LFunction_eq_zero_re

/-! ## Exponent `17/131` (DoubleSieve3) -/

theorem goldbach_unconditional_seventeen_131sts :
    ∀ θ : ℝ, (17 / 131 : ℝ) < θ →
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ :=
  Goldbach.goldbach_exceptional_double_sieve3 LFunction_eq_zero_re

theorem goldbach_unconditional_energy_two_seventeen_131sts (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X,
      (energy 2 A : ℝ) ≥ (A.card : ℝ) ^ 4 * (X : ℝ) ^ (-((17 / 131 : ℝ) + ε)) :=
  Goldbach.goldbach_energy_two_seventeen_131sts LFunction_eq_zero_re ε hε

theorem goldbach_unconditional_small_energy_seventeen_131sts (k : ℕ) (hk : 1 ≤ k)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X, ∀ κ : ℝ, 0 ≤ κ →
      (energy k A : ℝ) ≤ κ * (A.card : ℝ) ^ k →
      (A.card : ℝ) ^ k ≤ κ * (X : ℝ) ^ ((17 / 131 : ℝ) + ε) :=
  Goldbach.goldbach_small_energy_seventeen_131sts LFunction_eq_zero_re k hk ε hε

theorem goldbach_unconditional_few_pairs_seventeen_131sts :
    ∀ θ : ℝ, (17 / 131 : ℝ) < θ →
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
        (((Finset.Icc X (2 * X)).filter fun n =>
          Even n ∧ (primePairs n : ℝ) < (1 / 96000 : ℝ) * (n : ℝ) / Real.log n ^ 2).card : ℝ)
          ≤ C * (X : ℝ) ^ θ :=
  Goldbach.goldbach_few_pairs_seventeen_131sts LFunction_eq_zero_re

/-! ## Exponent `83/641` (DoubleSieve4) -/

theorem goldbach_unconditional_eighty_three_641sts :
    ∀ θ : ℝ, (83 / 641 : ℝ) < θ →
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ :=
  Goldbach.goldbach_exceptional_double_sieve4 LFunction_eq_zero_re

theorem goldbach_unconditional_energy_two_eighty_three_641sts (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X,
      (energy 2 A : ℝ) ≥ (A.card : ℝ) ^ 4 * (X : ℝ) ^ (-((83 / 641 : ℝ) + ε)) :=
  Goldbach.goldbach_energy_two_eighty_three_641sts LFunction_eq_zero_re ε hε

theorem goldbach_unconditional_small_energy_eighty_three_641sts (k : ℕ) (hk : 1 ≤ k)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X, ∀ κ : ℝ, 0 ≤ κ →
      (energy k A : ℝ) ≤ κ * (A.card : ℝ) ^ k →
      (A.card : ℝ) ^ k ≤ κ * (X : ℝ) ^ ((83 / 641 : ℝ) + ε) :=
  Goldbach.goldbach_small_energy_eighty_three_641sts LFunction_eq_zero_re k hk ε hε

theorem goldbach_unconditional_few_pairs_eighty_three_641sts :
    ∀ θ : ℝ, (83 / 641 : ℝ) < θ →
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
        (((Finset.Icc X (2 * X)).filter fun n =>
          Even n ∧ (primePairs n : ℝ) < (1 / 768000 : ℝ) * (n : ℝ) / Real.log n ^ 2).card : ℝ)
          ≤ C * (X : ℝ) ^ θ :=
  Goldbach.goldbach_few_pairs_eighty_three_641sts LFunction_eq_zero_re

/-! ## Exponent `29/225` (DoubleSieve6, headline unconditional bounds) -/

/-- Headline unconditional textbook-form exceptional-set theorem: for every `θ > 29/225`,
at most `C·X^θ` even integers `n` with `4 ≤ n ≤ X` are not a sum of two primes. -/
theorem goldbach_unconditional_classical_twenty_nine_225ths :
    ∀ θ : ℝ, (29 / 225 : ℝ) < θ →
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → ((classicalFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ :=
  Goldbach.goldbach_exceptional_classical_29_225 LFunction_eq_zero_re

/-- Headline unconditional dyadic exceptional-set theorem: `#sumFailures X ≪_θ X^θ` for every `θ > 29/225`. -/
theorem goldbach_unconditional_twenty_nine_225ths :
    ∀ θ : ℝ, (29 / 225 : ℝ) < θ →
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ :=
  Goldbach.goldbach_exceptional_double_sieve6 LFunction_eq_zero_re

/-- Hereditary `k`-fold additive energy bound at exponent `29/225`. -/
theorem goldbach_unconditional_energy_twenty_nine_225ths (k : ℕ) (hk : 1 ≤ k)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X,
      (energy k A : ℝ) ≥ (A.card : ℝ) ^ (2 * k) * (X : ℝ) ^ (-((29 / 225 : ℝ) + ε)) :=
  Goldbach.goldbach_energy_twenty_nine_225ths LFunction_eq_zero_re k hk ε hε

/-- Additive energy `E₂(A)` lower bound at exponent `29/225`. -/
theorem goldbach_unconditional_energy_two_twenty_nine_225ths (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X,
      (energy 2 A : ℝ) ≥ (A.card : ℝ) ^ 4 * (X : ℝ) ^ (-((29 / 225 : ℝ) + ε)) :=
  Goldbach.goldbach_energy_two_twenty_nine_225ths LFunction_eq_zero_re ε hε

/-- Small-energy consequence at exponent `29/225`. -/
theorem goldbach_unconditional_small_energy_twenty_nine_225ths (k : ℕ) (hk : 1 ≤ k)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X, ∀ κ : ℝ, 0 ≤ κ →
      (energy k A : ℝ) ≤ κ * (A.card : ℝ) ^ k →
      (A.card : ℝ) ^ k ≤ κ * (X : ℝ) ^ ((29 / 225 : ℝ) + ε) :=
  Goldbach.goldbach_small_energy_twenty_nine_225ths LFunction_eq_zero_re k hk ε hε

end Goldbach.Unconditional
