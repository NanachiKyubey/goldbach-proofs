import Goldbach.DoubleSieve4Defs
import Goldbach.EnergyThirdChecks

/-!
# Corollaries of the energy bound at exponent 83/641 (double sieve 4)

The three corollaries of `EnergyDoubleSieve.lean` with `2/15` replaced by `ds4Theta = 83/641`, each from the
statement `ds4_energy_target` as a hypothesis (so this file imports no DS4 proof module and no certificate):

* `goldbach_energy_two_eighty_three_641sts_of`: `k = 2`, `#{a + b = c + d} ≥ |A|⁴ X^(-83/641-ε)`;
* `goldbach_exceptional_eighty_three_641sts_of_energy_of`: `k = 1`, `#sumFailures X ≤ X^(83/641+ε)` for large `X`;
* `goldbach_small_energy_eighty_three_641sts_of`: `E_k(A) ≤ κ |A|^k` forces `|A|^k ≤ κ X^(83/641+ε)`.

The hypothesis-free versions `goldbach_energy_two_eighty_three_641sts`, ... are in `EnergyDoubleSieve4.lean`
(assembly), which feeds `goldbach_energy_eighty_three_641sts : ds4_energy_target` into these.
-/

namespace Goldbach

open Finset

/-- The case `k = 2`: `#{a + b = c + d} ≥ |A|⁴ X^(-83/641-ε)` for every set of Goldbach failures. -/
theorem goldbach_energy_two_eighty_three_641sts_of (hE : ds4_energy_target) (H : DirichletLZerosOnLine)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X,
      (energy 2 A : ℝ) ≥ (A.card : ℝ) ^ 4 * (X : ℝ) ^ (-(ds4Theta + ε)) :=
  hE H 2 (by norm_num) ε hε

/-- The case `k = 1`: for large `X`, `#sumFailures X ≤ X^(83/641+ε)`. -/
theorem goldbach_exceptional_eighty_three_641sts_of_energy_of (hE : ds4_energy_target)
    (H : DirichletLZerosOnLine) (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ((sumFailures X).card : ℝ) ≤ (X : ℝ) ^ (ds4Theta + ε) := by
  obtain ⟨X₀, hX₀⟩ := hE H 1 le_rfl ε hε
  refine ⟨max X₀ 1, fun X hX => ?_⟩
  have hX0 : X₀ ≤ X := le_of_max_le_left hX
  have hX1 : 1 ≤ X := le_of_max_le_right hX
  have h := hX₀ X hX0 (sumFailures X) (Finset.Subset.refl _)
  rw [energy_one] at h
  have hx0 : (0 : ℝ) < X := by exact_mod_cast hX1
  have hpos : 0 < (X : ℝ) ^ (ds4Theta + ε) := Real.rpow_pos_of_pos hx0 _
  rw [Real.rpow_neg hx0.le, ← div_eq_mul_inv, ge_iff_le, div_le_iff₀ hpos] at h
  have hm : (0 : ℝ) ≤ ((sumFailures X).card : ℝ) := Nat.cast_nonneg _
  by_cases hm0 : ((sumFailures X).card : ℝ) = 0
  · rw [hm0]
    exact hpos.le
  · have hmpos : 0 < ((sumFailures X).card : ℝ) := lt_of_le_of_ne hm (Ne.symm hm0)
    have h2 : ((sumFailures X).card : ℝ) * ((sumFailures X).card : ℝ) ≤
        ((sumFailures X).card : ℝ) * (X : ℝ) ^ (ds4Theta + ε) := by
      simpa [pow_two] using h
    exact le_of_mul_le_mul_left h2 hmpos

/-- Sets of Goldbach failures with `k`-fold energy at most `κ |A|^k` have
`|A|^k ≤ κ X^(83/641+ε)` for large `X` (for `k = 2`, `κ = 2`: Sidon sets). -/
theorem goldbach_small_energy_eighty_three_641sts_of (hE : ds4_energy_target) (H : DirichletLZerosOnLine)
    (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X, ∀ κ : ℝ, 0 ≤ κ →
      (energy k A : ℝ) ≤ κ * (A.card : ℝ) ^ k →
      (A.card : ℝ) ^ k ≤ κ * (X : ℝ) ^ (ds4Theta + ε) := by
  obtain ⟨X₀, hX₀⟩ := hE H k hk ε hε
  refine ⟨max X₀ 1, fun X hX A hA κ hκ hsmall => ?_⟩
  have hX0 : X₀ ≤ X := le_of_max_le_left hX
  have hX1 : 1 ≤ X := le_of_max_le_right hX
  have h := hX₀ X hX0 A hA
  have hx0 : (0 : ℝ) < X := by exact_mod_cast hX1
  have hpos : 0 < (X : ℝ) ^ (ds4Theta + ε) := Real.rpow_pos_of_pos hx0 _
  rw [Real.rpow_neg hx0.le, ← div_eq_mul_inv, ge_iff_le, div_le_iff₀ hpos] at h
  rcases Nat.eq_zero_or_pos A.card with h0 | hcard
  · rw [h0, Nat.cast_zero, zero_pow (by omega)]
    exact mul_nonneg hκ hpos.le
  · have hm : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hcard
    have hmk : 0 < (A.card : ℝ) ^ k := pow_pos hm k
    have h2 : (A.card : ℝ) ^ k * (A.card : ℝ) ^ k ≤
        (A.card : ℝ) ^ k * (κ * (X : ℝ) ^ (ds4Theta + ε)) := calc
      _ = (A.card : ℝ) ^ (2 * k) := by rw [← pow_add, two_mul]
      _ ≤ (energy k A : ℝ) * (X : ℝ) ^ (ds4Theta + ε) := h
      _ ≤ (κ * (A.card : ℝ) ^ k) * (X : ℝ) ^ (ds4Theta + ε) :=
        mul_le_mul_of_nonneg_right hsmall hpos.le
      _ = _ := by ring
    exact le_of_mul_le_mul_left h2 hmk

end Goldbach
