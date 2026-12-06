import Goldbach.LinnikConstantsAuxGrowth
import Goldbach.LinnikConstantsAuxSample
import Goldbach.LinnikConstantsAuxSum
import Goldbach.LinnikConstantsAuxMass
import Goldbach.LinnikConstantsAuxSingular
import Goldbach.HeathBrownAuxDivisors

/-! The elementary constants and singular-series estimates for four-power Linnik. -/

namespace Goldbach

open Filter Finset Linnik
open scoped Topology
noncomputable section

theorem lk_twin_of : lk_twin := twin_bounds

theorem lk_order_growth_of : lk_order_growth := order_growth

theorem lk_order_sample_of : lk_order_sample := order_sample

theorem lk_order_sum_of : lk_order_sum :=
  order_sum_of_bounds lk_order_growth_of lk_order_sample_of

private lemma cutoff_power_lower {X : ℕ} (hX : 8 ≤ X) :
    0 < Q₀ X ∧ (X : ℝ) ^ (1 / 12 : ℝ) / 2 ≤ (Q₀ X : ℝ) ^ (1 / 4 : ℝ) := by
  have hX0 : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX3 : (2 : ℝ) ≤ (X : ℝ) ^ (1 / 3 : ℝ) := by
    calc
      _ = (8 : ℝ) ^ (1 / 3 : ℝ) := by
        rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hX) (by norm_num)
  have hf : (X : ℝ) ^ (1 / 3 : ℝ) < (Q₀ X : ℝ) + 1 := Nat.lt_floor_add_one _
  have hQ : (X : ℝ) ^ (1 / 3 : ℝ) / 2 ≤ (Q₀ X : ℝ) := by linarith
  have hQ0 : (0 : ℝ) < (Q₀ X : ℝ) := by linarith
  refine ⟨Nat.cast_pos.mp hQ0, ?_⟩
  have h2pow : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 4 : ℝ) ≤ 1)
  calc
    _ ≤ (X : ℝ) ^ (1 / 12 : ℝ) / (2 : ℝ) ^ (1 / 4 : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) h2pow
    _ = ((X : ℝ) ^ (1 / 3 : ℝ) / 2) ^ (1 / 4 : ℝ) := by
      rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hX0.le]
      norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hQ (by norm_num)

private lemma divisors_uniform_power :
    ∃ B : ℝ, 0 < B ∧ ∀ X n : ℕ, 0 < n → n ≤ Y X →
      (n.divisors.card : ℝ) ≤ B * (X : ℝ) ^ (1 / 24 : ℝ) := by
  obtain ⟨A, hA, hdiv⟩ := card_divisors_pow_le 24
  refine ⟨(2 * A) ^ (1 / 24 : ℝ), by positivity, fun X n hn hXY => ?_⟩
  have hX : (n : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hXY
  calc
    (n.divisors.card : ℝ) =
        ((n.divisors.card : ℝ) ^ (24 : ℕ)) ^ (1 / 24 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
    _ ≤ ((2 * A) * (X : ℝ)) ^ (1 / 24 : ℝ) := by
      apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
      calc
        _ ≤ A * (n : ℝ) := hdiv n hn.ne'
        _ ≤ A * (2 * (X : ℝ)) := mul_le_mul_of_nonneg_left hX hA.le
        _ = _ := by ring
    _ = _ := Real.mul_rpow (by positivity) (Nat.cast_nonneg _)

private lemma singularTrunc_eventually :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, 0 < n → n ≤ Y X → Even n →
      |singularTrunc (Q₀ X) n - series n| ≤ ε := by
  obtain ⟨K, hK, htail⟩ := singular_uniform_bound lk_twin_of
  obtain ⟨B, hB, hdiv⟩ := divisors_uniform_power
  intro ε hε
  have hlim : Tendsto (fun X : ℕ => (2 * K * B) * (X : ℝ) ^ (-(1 / 24 : ℝ))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 24)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_def, mul_zero] using h.const_mul (2 * K * B)
  filter_upwards [eventually_ge_atTop 8, hlim.eventually_le_const hε] with X hX hlim'
  intro n hn hnX he
  have hX0 : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQ := cutoff_power_lower hX
  have hRpow : 0 < (Q₀ X : ℝ) ^ (1 / 4 : ℝ) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr hQ.1) _
  calc
    _ ≤ K * (n.divisors.card : ℝ) / (Q₀ X : ℝ) ^ (1 / 4 : ℝ) := htail n (Q₀ X) hn he hQ.1
    _ ≤ K * (B * (X : ℝ) ^ (1 / 24 : ℝ)) / (Q₀ X : ℝ) ^ (1 / 4 : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hdiv X n hn hnX) hK) hRpow.le
    _ ≤ K * (B * (X : ℝ) ^ (1 / 24 : ℝ)) / ((X : ℝ) ^ (1 / 12 : ℝ) / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hQ.2
    _ = (2 * K * B) * (X : ℝ) ^ (-(1 / 24 : ℝ)) := by
      have hratio : (X : ℝ) ^ (1 / 24 : ℝ) / (X : ℝ) ^ (1 / 12 : ℝ) =
          (X : ℝ) ^ (-(1 / 24 : ℝ)) := by
        rw [← Real.rpow_sub hX0]
        norm_num
      rw [← hratio]
      ring
    _ ≤ ε := hlim'

theorem lk_arithmetic_of : lk_arithmetic :=
  ⟨fun _ hn _ => localMass_eq_shiftFactor hn.ne',
    ⟨Real.exp 1, Real.exp_pos _, fun t _ => hWeight_prefix_le t⟩,
    singularTrunc_eventually⟩

end
end Goldbach
