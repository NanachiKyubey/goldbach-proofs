import GRHCompact
import Goldbach.SieveRange
import Goldbach.SieveRange2
import Goldbach.PowerSavingThird
import Goldbach.GeneralCounts
import Goldbach.EnergyThird
import Goldbach.Semiprime
import Goldbach.Linnik5
import Goldbach.SingleNPanGRH

/-!
# Unconditional core theorems (direct import of GRH `Main`)

Every theorem in this file applies a conditional theorem from `Goldbach.*` directly to
`LFunction_eq_zero_re : DirichletLZerosOnLine` from the vendored compact GRH proof (`Main`).
No stand-in axiom is declared.
-/

namespace Goldbach.Unconditional

open Goldbach Finset Filter

/-- Exceptional set of the binary Goldbach problem: `#sumFailures X ≪_θ X^θ` for every `θ > 1/4`. -/
theorem goldbach_unconditional_quarter :
    ∀ θ : ℝ, (1 / 4 : ℝ) < θ →
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ :=
  Goldbach.goldbach_exceptional_quarter LFunction_eq_zero_re

/-- Exceptional set bound at exponent `1/3` (separate proof route). -/
theorem goldbach_unconditional_third :
    ∀ θ : ℝ, (1 / 3 : ℝ) < θ →
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ :=
  Goldbach.goldbach_exceptional_third LFunction_eq_zero_re

/-- Power-saving asymptotic for the weighted Goldbach count outside `O(X^θ)` targets. -/
theorem goldbach_unconditional_asymptotic_third :
    ∀ θ : ℝ, (1 / 3 : ℝ) < θ → ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      (((Finset.Icc X (2 * X)).filter fun n =>
        (X : ℝ) ^ (1 - δ) <
          |goldbachR n - (n : ℝ) * singularTrunc ⌊(X : ℝ) ^ (1 / 3 : ℝ)⌋₊ n|).card : ℝ)
        ≤ C * (X : ℝ) ^ θ :=
  Goldbach.goldbach_asymptotic_third LFunction_eq_zero_re

/-- All but `O(X^θ)` even `n ∈ [X, 2X]` have at least `n / (4 log² n)` ordered prime pairs. -/
theorem goldbach_unconditional_many_representations_third :
    ∀ θ : ℝ, (1 / 3 : ℝ) < θ → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      (((Finset.Icc X (2 * X)).filter fun n =>
        Even n ∧ (primePairs n : ℝ) < (n : ℝ) / (4 * Real.log n ^ 2)).card : ℝ)
        ≤ C * (X : ℝ) ^ θ :=
  Goldbach.goldbach_many_representations_third LFunction_eq_zero_re

/-- `#sumFailures X ≪_θ X^θ` for every `θ > 0.1841084030870174` (Buchstab range). -/
theorem goldbach_unconditional_buchstab :
    ∀ θ : ℝ, (1841084030870174 / 10000000000000000 : ℝ) < θ →
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ :=
  Goldbach.goldbach_exceptional_buchstab LFunction_eq_zero_re

/-- Hereditary `k`-fold additive energy bound at exponent `1/3`. -/
theorem goldbach_unconditional_energy_third :
    ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε →
      ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X,
        (energy k A : ℝ) ≥ (A.card : ℝ) ^ (2 * k) * (X : ℝ) ^ (-((1 / 3 : ℝ) + ε)) :=
  Goldbach.goldbach_energy_third LFunction_eq_zero_re

/-- Semiprime exceptional set: for `0 < γ < 1/2` and `θ > γ`, all but `O(X^θ)` even `n ∈ [X, 2X]`
are `p + q₁ q₂` with primes `p, q₁, q₂` and `z ≤ q₁ < 2z`, `z = ⌈X^γ⌉`. -/
theorem goldbach_unconditional_semiprime_exceptional :
    ∀ γ : ℝ, 0 < γ → γ < (1 / 2 : ℝ) → ∀ θ : ℝ, γ < θ →
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ((semiprimeFailures γ X).card : ℝ) ≤ C * (X : ℝ) ^ θ :=
  Goldbach.goldbach_semiprime_exceptional LFunction_eq_zero_re

/-- For every `ε > 0`, all but `O(X^ε)` even `n ∈ [X, 2X]` are `p + q₁ q₂` with primes
`p, q₁, q₂` and `q₁ ≤ n^ε`. -/
theorem goldbach_unconditional_semiprime_small_factor :
    ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
        ((semiprimeSmallFactorFailures ε X).card : ℝ) ≤ C * (X : ℝ) ^ ε :=
  Goldbach.goldbach_semiprime_small_factor LFunction_eq_zero_re

/-- Semiprime exceptional set with small prime factor restricted to a dyadic interval. -/
theorem goldbach_unconditional_semiprime_exceptional_interval (γ : ℝ)
    (hγ : 0 < γ) (hγ' : γ < 1 / 2) (θ : ℝ) (hθ : γ < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      ((semiprimeIntervalFailures γ X).card : ℝ) ≤ C * (X : ℝ) ^ θ :=
  Goldbach.goldbach_semiprime_exceptional_interval LFunction_eq_zero_re γ hγ hγ' θ hθ

/-- Every sufficiently large even `N` is a sum of two primes and five powers of two with
positive exponents. -/
theorem linnik_five_powers_unconditional :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
      ∃ p q ν₁ ν₂ ν₃ ν₄ ν₅ : ℕ,
        Nat.Prime p ∧ Nat.Prime q ∧
          1 ≤ ν₁ ∧ 1 ≤ ν₂ ∧ 1 ≤ ν₃ ∧ 1 ≤ ν₄ ∧ 1 ≤ ν₅ ∧
          p + q + 2 ^ ν₁ + 2 ^ ν₂ + 2 ^ ν₃ + 2 ^ ν₄ + 2 ^ ν₅ = N :=
  Goldbach.linnik_five_powers LFunction_eq_zero_re

/-- Quantitative log-weighted lower bound for two primes and five powers of two. -/
theorem linnik_five_powers_weighted_unconditional :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      Even N → (Goldbach.Linnik5.margin5 - ε) * Goldbach.Linnik5.scale5 N ≤
        Goldbach.Linnik.primeCount N 5) ∧
    ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
      (1 / 2 : ℝ) * Goldbach.Linnik5.scale5 N ≤ Goldbach.Linnik.primeCount N 5 :=
  Goldbach.linnik_five_powers_weighted LFunction_eq_zero_re

/-- Single-`N` Pan decomposition: uniform error `O(N^{1-δ} log³ N)` for all `δ` and `N ≥ 2`. -/
theorem propA_decomposition_unconditional :
    ∃ C : ℝ, 0 < C ∧ ∀ (δ : ℝ) (N : ℕ), 2 ≤ N →
      |Goldbach.SingleN.rN N -
        (Goldbach.SingleN.panMain (Goldbach.SingleN.panCut δ N) N -
          Goldbach.SingleN.panT (Goldbach.SingleN.panCut δ N) N)| ≤
        C * (N : ℝ) ^ (1 - δ) * Real.log (N : ℝ) ^ 3 :=
  Goldbach.SingleN.propA_decomposition LFunction_eq_zero_re

/-- Implication form of the single-`N` decomposition: the unproved one-sided hypothesis (W1)
implies Goldbach's conjecture for all sufficiently large even `N`. -/
theorem propA_goldbach_of_W1_unconditional :
    ∀ δ ≤ (1 / 2 : ℝ),
      (∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
        Goldbach.SingleN.panT (Goldbach.SingleN.panCut δ N) N ≤
          Goldbach.SingleN.panMain (Goldbach.SingleN.panCut δ N) N -
            (N : ℝ) ^ (1 - δ) * Real.log (N : ℝ) ^ 4) →
      ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → Even N →
        ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = N :=
  Goldbach.SingleN.propA_goldbach_of_W1 LFunction_eq_zero_re

end Goldbach.Unconditional
