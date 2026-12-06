import Goldbach.EnergyKClosing

/-!
# Theorem A: hereditary `k`-fold energy of the Goldbach exceptional set

Under GRH for Dirichlet L-functions, for every integer `k ≥ 1` and every `ε > 0`, for all large
`X` every set `A` of even numbers in `[X, 2X]` that are not sums of two primes satisfies
`E_k(A) ≥ |A|^(2k) X^(-1/3-ε)`, where `E_k(A)` counts the pairs of `k`-tuples of elements of `A`
with equal sums (`Goldbach.energy`).

The proof (`EnergyK*.lean`) is the rank-one closing of `goldbach_exceptional_third` with the
spectral majorant `|Â|²/(ηm)²` replaced by `|Â|^(2k)/(η'm)^(2k)`: the case `k = 1` is the
statement `|A| ≤ X^(1/3+ε)` (as `E_1(A) = |A|`).
-/

namespace Goldbach

open Finset

/-- **Theorem A.** Under GRH, for every `k ≥ 1` and `ε > 0`, for all large `X`, every set `A` of
Goldbach failures in `[X, 2X]` has `k`-fold additive energy at least `|A|^(2k) X^(-1/3-ε)`. -/
theorem goldbach_energy_third : DirichletLZerosOnLine → ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε →
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X,
      (energy k A : ℝ) ≥ (A.card : ℝ) ^ (2 * k) * (X : ℝ) ^ (-(1 / 3 + ε)) := by
  intro H k hk ε hε
  have hθ : (1 / 3 : ℝ) < 1 / 3 + ε := by linarith
  let p := GeneralTargets.exponentsFor (1 / 3 + ε) hθ
  obtain ⟨X₁, hX₁, hnone⟩ := EnergyK.rank_no_targets_k H p k hk
  refine ⟨X₁, fun X hX A hA => ?_⟩
  have hx1 : (1 : ℝ) ≤ X := Nat.one_le_cast.mpr (by omega)
  have hx0 : (0 : ℝ) < X := by linarith
  rcases A.eq_empty_or_nonempty with hempty | hne
  · subst hempty
    have hzero : ((∅ : Finset ℕ).card : ℝ) ^ (2 * k) = 0 := by
      rw [card_empty, Nat.cast_zero]
      exact zero_pow (by omega)
    rw [hzero, zero_mul]
    exact Nat.cast_nonneg _
  · have hlt : m A ^ (2 * k) < x X ^ a p * (energy k A : ℝ) := by
      by_contra hge
      exact hnone X hX A ⟨hA, hne, le_of_not_gt hge⟩
    have ha : a p ≤ 1 / 3 + ε := by
      change 1 / 2 - (1 / 2 - min (1 / 3 + ε) (5 / 12)) ≤ 1 / 3 + ε
      linarith [min_le_left (1 / 3 + ε) (5 / 12)]
    have hxa : 0 < x X ^ a p := Real.rpow_pos_of_pos hx0 _
    have hxX : 0 < x X := hx0
    have h1 : m A ^ (2 * k) * x X ^ (-(a p)) ≤ (energy k A : ℝ) := by
      rw [Real.rpow_neg hxX.le, ← div_eq_mul_inv, div_le_iff₀ hxa]
      linarith
    have h2 : (X : ℝ) ^ (-(1 / 3 + ε)) ≤ x X ^ (-(a p)) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    calc
      (A.card : ℝ) ^ (2 * k) * (X : ℝ) ^ (-(1 / 3 + ε)) ≤ m A ^ (2 * k) * x X ^ (-(a p)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ _ := h1

/-- The case `k = 2`: `#{a + b = c + d} ≥ |A|⁴ X^(-1/3-ε)` for every set of Goldbach failures. -/
theorem goldbach_energy_two_third (H : DirichletLZerosOnLine) (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X,
      (energy 2 A : ℝ) ≥ (A.card : ℝ) ^ 4 * (X : ℝ) ^ (-(1 / 3 + ε)) :=
  goldbach_energy_third H 2 (by norm_num) ε hε

end Goldbach
