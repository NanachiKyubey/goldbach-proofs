import Goldbach.SieveRange4
import Goldbach.EnergySeventhClosing

/-!
# Theorem A at exponent 1/7: hereditary `k`-fold energy of the Goldbach exceptional set

Under GRH for Dirichlet L-functions, for every integer `k ≥ 1` and every `ε > 0`, for all large
`X` every set `A` of even numbers in `[X, 2X]` that are not sums of two primes satisfies
`E_k(A) ≥ |A|^(2k) X^(-1/7-ε)`, where `E_k(A)` counts the pairs of `k`-tuples of elements of `A`
with equal sums (`Goldbach.energy`). This is `Goldbach.goldbach_energy_third` with `1/7` in place of
`1/3`; the case `k = 1` is the count `|A| ≤ X^(1/7+ε)` of
`Goldbach.goldbach_exceptional_sieve_weights_seventh`.

The proof (`EnergySeventh*.lean`) is the stage-4 closing (`SieveRange4Closing*`, `SieveRange4Gap*`,
`SieveRange4Pieces`) with every lower bound for `m = |A|` replaced by a lower bound for the
effective size `M_k = m^(2k) / E_k`. The physical weight and its three interfaces
(`sr4_physical_inputs`) are those of stage 4; no new certificate is used.
-/

namespace Goldbach

open Finset

/-- **Theorem A at 1/7.** Under GRH, for every `k ≥ 1` and `ε > 0`, for all large `X`, every set
`A` of Goldbach failures in `[X, 2X]` has `k`-fold additive energy at least
`|A|^(2k) X^(-1/7-ε)`. -/
theorem goldbach_energy_seventh : DirichletLZerosOnLine → ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε →
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X,
      (energy k A : ℝ) ≥ (A.card : ℝ) ^ (2 * k) * (X : ℝ) ^ (-(1 / 7 + ε)) := by
  intro H k hk ε hε
  obtain ⟨hSigns, hMean, hClasses⟩ := sr4_physical_inputs
  exact EnergySeventh.energy_seventh_of_physical hSigns hMean hClasses H k hk ε hε

/-- The case `k = 2`: `#{a + b = c + d} ≥ |A|⁴ X^(-1/7-ε)` for every set of Goldbach failures. -/
theorem goldbach_energy_two_seventh (H : DirichletLZerosOnLine) (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X,
      (energy 2 A : ℝ) ≥ (A.card : ℝ) ^ 4 * (X : ℝ) ^ (-(1 / 7 + ε)) :=
  goldbach_energy_seventh H 2 (by norm_num) ε hε

end Goldbach
