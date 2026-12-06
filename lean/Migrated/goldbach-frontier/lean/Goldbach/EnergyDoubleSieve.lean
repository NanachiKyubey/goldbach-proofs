import Goldbach.DoubleSieve
import Goldbach.EnergyDoubleSieveClosing
import Goldbach.EnergyThirdChecks

/-!
# Theorem A at exponent 2/15: hereditary `k`-fold energy of the Goldbach exceptional set

Under GRH for Dirichlet L-functions, for every integer `k ≥ 1` and every `ε > 0`, for all large
`X` every set `A` of even numbers in `[X, 2X]` that are not sums of two primes satisfies
`E_k(A) ≥ |A|^(2k) X^(-2/15-ε)` (`Goldbach.energy`). This is `Goldbach.goldbach_energy_seventh` with
`2/15` in place of `1/7`: the double-sieve closing (`DoubleSieveClosing*`) run with the `2k`-th
moment majorant (`EnergyDoubleSieve*.lean`). The interfaces and the
certificate are those of `Goldbach.goldbach_exceptional_double_sieve`; no new certificate is used.
-/

namespace Goldbach

open Finset

/-- **Theorem A at 2/15.** Under GRH, for every `k ≥ 1` and `ε > 0`, for all large `X`, every set
`A` of Goldbach failures in `[X, 2X]` has `k`-fold additive energy at least
`|A|^(2k) X^(-2/15-ε)`. -/
theorem goldbach_energy_two_fifteenths : DirichletLZerosOnLine → ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε →
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X,
      (energy k A : ℝ) ≥ (A.card : ℝ) ^ (2 * k) * (X : ℝ) ^ (-(2 / 15 + ε)) := by
  intro H k hk ε hε
  exact EnergyDS.energy_ds_of ds_signs_minus_of ds_signs_plus_of
    (ds_gap_of ds_signs_minus_of ds_signs_plus_of ds_R_basic_of ds_classes_of
      (ds_marked_mean_of ds_rough_count_of ds_delay_of) ds_rho_regular_of ds_rho_mass_of ds_delay_of
      ds_grid_error_of ds_mean_lower_of)
    ds_prime_whole_of (ds_R_norm_of ds_R_basic_of) ds_R_envelope_of ds_R_window_closed
    ds_rect_sizes_of ds_weight_norm_of ds_decomposition_of ds_rect_modes_of ds_typeI_level_of
    dsTauMinus dsTauPlus (1 / 50) (by norm_num) ds_certificate H k hk ε hε

/-- The case `k = 2`: `#{a + b = c + d} ≥ |A|⁴ X^(-2/15-ε)` for every set of Goldbach failures. -/
theorem goldbach_energy_two_two_fifteenths (H : DirichletLZerosOnLine) (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X,
      (energy 2 A : ℝ) ≥ (A.card : ℝ) ^ 4 * (X : ℝ) ^ (-(2 / 15 + ε)) :=
  goldbach_energy_two_fifteenths H 2 (by norm_num) ε hε

/-- The case `k = 1`: for large `X`, `#sumFailures X ≤ X^(2/15+ε)`. -/
theorem goldbach_exceptional_two_fifteenths_of_energy (H : DirichletLZerosOnLine) (ε : ℝ)
    (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ((sumFailures X).card : ℝ) ≤ (X : ℝ) ^ (2 / 15 + ε) := by
  obtain ⟨X₀, hX₀⟩ := goldbach_energy_two_fifteenths H 1 le_rfl ε hε
  refine ⟨max X₀ 1, fun X hX => ?_⟩
  have hX0 : X₀ ≤ X := le_of_max_le_left hX
  have hX1 : 1 ≤ X := le_of_max_le_right hX
  have h := hX₀ X hX0 (sumFailures X) (Finset.Subset.refl _)
  rw [energy_one] at h
  have hx0 : (0 : ℝ) < X := by exact_mod_cast hX1
  have hpos : 0 < (X : ℝ) ^ (2 / 15 + ε) := Real.rpow_pos_of_pos hx0 _
  rw [Real.rpow_neg hx0.le, ← div_eq_mul_inv, ge_iff_le, div_le_iff₀ hpos] at h
  have hm : (0 : ℝ) ≤ ((sumFailures X).card : ℝ) := Nat.cast_nonneg _
  by_cases hm0 : ((sumFailures X).card : ℝ) = 0
  · rw [hm0]
    exact hpos.le
  · have hmpos : 0 < ((sumFailures X).card : ℝ) := lt_of_le_of_ne hm (Ne.symm hm0)
    have h2 : ((sumFailures X).card : ℝ) * ((sumFailures X).card : ℝ) ≤
        ((sumFailures X).card : ℝ) * (X : ℝ) ^ (2 / 15 + ε) := by
      simpa [pow_two] using h
    exact le_of_mul_le_mul_left h2 hmpos

/-- Sets of Goldbach failures with `k`-fold energy at most `κ |A|^k` have
`|A|^k ≤ κ X^(2/15+ε)` for large `X` (for `k = 2`, `κ = 2`: Sidon sets). -/
theorem goldbach_small_energy_two_fifteenths (H : DirichletLZerosOnLine) (k : ℕ) (hk : 1 ≤ k)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X, ∀ κ : ℝ, 0 ≤ κ →
      (energy k A : ℝ) ≤ κ * (A.card : ℝ) ^ k →
      (A.card : ℝ) ^ k ≤ κ * (X : ℝ) ^ (2 / 15 + ε) := by
  obtain ⟨X₀, hX₀⟩ := goldbach_energy_two_fifteenths H k hk ε hε
  refine ⟨max X₀ 1, fun X hX A hA κ hκ hsmall => ?_⟩
  have hX0 : X₀ ≤ X := le_of_max_le_left hX
  have hX1 : 1 ≤ X := le_of_max_le_right hX
  have h := hX₀ X hX0 A hA
  have hx0 : (0 : ℝ) < X := by exact_mod_cast hX1
  have hpos : 0 < (X : ℝ) ^ (2 / 15 + ε) := Real.rpow_pos_of_pos hx0 _
  rw [Real.rpow_neg hx0.le, ← div_eq_mul_inv, ge_iff_le, div_le_iff₀ hpos] at h
  rcases Nat.eq_zero_or_pos A.card with h0 | hcard
  · rw [h0, Nat.cast_zero, zero_pow (by omega)]
    exact mul_nonneg hκ hpos.le
  · have hm : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hcard
    have hmk : 0 < (A.card : ℝ) ^ k := pow_pos hm k
    have h2 : (A.card : ℝ) ^ k * (A.card : ℝ) ^ k ≤
        (A.card : ℝ) ^ k * (κ * (X : ℝ) ^ (2 / 15 + ε)) := calc
      _ = (A.card : ℝ) ^ (2 * k) := by rw [← pow_add, two_mul]
      _ ≤ (energy k A : ℝ) * (X : ℝ) ^ (2 / 15 + ε) := h
      _ ≤ (κ * (A.card : ℝ) ^ k) * (X : ℝ) ^ (2 / 15 + ε) :=
        mul_le_mul_of_nonneg_right hsmall hpos.le
      _ = _ := by ring
    exact le_of_mul_le_mul_left h2 hmk

end Goldbach
