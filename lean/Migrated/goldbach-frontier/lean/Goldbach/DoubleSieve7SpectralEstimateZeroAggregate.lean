import Goldbach.DoubleSieve7SpectralEstimateZero
import Batteries.Tactic.OpenPrivate

namespace Goldbach.DS7

open Finset DS5Plan

noncomputable section

open private shortNumerators_card from Goldbach.DoubleSieve7Determinant

/-- The total size of any collection of determinant fibers is at most
the number of signed numerator pairs. -/
theorem sum_determinantFiber_card_le (K n₁ n₂ : ℕ) (D : Finset ℤ) :
    (∑ d ∈ D, ((determinantFiber K n₁ n₂ d).card : ℝ)) ≤ (2 * (K : ℝ) + 1) ^ 2 := by
  let S := shortNumerators K ×ˢ shortNumerators K
  have hf : (∑ d ∈ D, (determinantFiber K n₁ n₂ d).card) =
      (S.filter (fun p => shortDeterminant n₁ n₂ p ∈ D)).card := by
    simp only [determinantFiber, card_eq_sum_ones, S]
    exact sum_fiberwise_eq_sum_filter _ _ _ _
  have hc : (S.filter (fun p => shortDeterminant n₁ n₂ p ∈ D)).card ≤ (2 * K + 1) ^ 2 := by
    rw [pow_two, ← shortNumerators_card, ← card_product]
    exact card_filter_le _ _
  exact_mod_cast hf.trans_le hc

/-- The inner weight is allowed to include the fixed modulus bump, so the
uniform pointwise budget applies directly to each elementary modulus average. -/
def determinantModulusSum (M R K n₁ n₂ : ℕ) (f d : ℤ) (W : (ℤ × ℤ) → ℕ → ℂ) : ℂ :=
  reducedModulusAverage M R f d (fun h => determinantCoeff K n₁ n₂ (fun p => W p h) d)

private theorem residual_card_le {I : Finset ℕ} {N : ℕ} (hI : I ⊆ Icc 1 N) :
    (I.card : ℝ) ≤ N := by
  exact_mod_cast (show I.card ≤ N by simpa [Nat.card_Icc] using card_le_card hI)

private theorem residual_sum_gcd_le {I : Finset ℕ} {N n₁ : ℕ} {D : ℝ}
    (hI : I ⊆ Icc 1 N) (hn₁ : 0 < n₁) (hD : (n₁.divisors.card : ℝ) ≤ D) :
    (∑ n₂ ∈ I, (n₁.gcd n₂ : ℝ)) ≤ N * D := by
  simp only [Nat.gcd_comm n₁]
  exact ((sum_le_sum_of_subset_of_nonneg hI (fun _ _ _ => Nat.cast_nonneg _)).trans
    (sum_gcd_le hn₁ N)).trans (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg _))

/-- Summing the zero-determinant term over the residual pairs pays only
the divisor budget for the mean gcd. The modulus factor is quadratic at
zero frequency and linear times the frequency divisor count otherwise. -/
theorem sum_norm_zeroDeterminant_le {M c K N : ℕ} {I : Finset ℕ} {U L D : ℝ}
    (hI : I ⊆ Icc 1 N) (hU : 0 ≤ U) (hL : 0 ≤ L) (hD₀ : 0 ≤ D)
    (hK : ∀ n ∈ I, (K : ℝ) / n ≤ L) (hD : ∀ n ∈ I, (n.divisors.card : ℝ) ≤ D)
    (f : ℤ) (W : ℕ → ℕ → (ℤ × ℤ) → ℕ → ℂ)
    (hW : ∀ n₁ ∈ I, ∀ n₂ ∈ I, ∀ p ∈ shortNumerators K ×ˢ shortNumerators K,
      ∀ h ∈ Icc 1 M, ‖W n₁ n₂ p h‖ ≤ U) :
    let B : ℝ := if f = 0 then (M : ℝ) ^ 2 else (M : ℝ) * (f.natAbs.divisors.card : ℝ)
    (∑ n₁ ∈ I, ∑ n₂ ∈ I,
      ‖determinantModulusSum M (c * n₁ * n₂) K n₁ n₂ f 0 (W n₁ n₂)‖) ≤
      (N : ℝ) ^ 2 * (1 + 2 * L * D) * U * B := by
  intro B
  have hB : 0 ≤ B := by dsimp [B]; split <;> positivity
  have hInner (n₁ n₂ : ℕ) (h₁ : n₁ ∈ I) (h₂ : n₂ ∈ I) :
      ‖determinantModulusSum M (c * n₁ * n₂) K n₁ n₂ f 0 (W n₁ n₂)‖ ≤
        ((1 + 2 * L * (n₁.gcd n₂ : ℝ)) * U) * B := by
    have hpos : 0 < n₁ := (mem_Icc.mp (hI h₁)).1
    have hFiber : ((determinantFiber K n₁ n₂ 0).card : ℝ) ≤
        1 + 2 * L * (n₁.gcd n₂ : ℝ) := calc
      _ ≤ _ := determinantFiber_card_le K n₁ n₂ hpos 0
      _ = 1 + 2 * ((K : ℝ) / n₁) * (n₁.gcd n₂ : ℝ) := by ring
      _ ≤ _ := by gcongr; exact hK n₁ h₁
    have hb (h : ℕ) (hh : h ∈ Icc 1 M) :
        ‖determinantCoeff K n₁ n₂ (fun p => W n₁ n₂ p h) 0‖ ≤
          (1 + 2 * L * (n₁.gcd n₂ : ℝ)) * U :=
      (norm_determinantCoeff_le (fun p hp => hW n₁ h₁ n₂ h₂ p hp h hh) 0).trans
        (mul_le_mul_of_nonneg_right hFiber hU)
    have hb₀ : 0 ≤ (1 + 2 * L * (n₁.gcd n₂ : ℝ)) * U := by positivity
    unfold determinantModulusSum
    by_cases hf : f = 0
    · subst f
      simpa [B] using reducedModulusAverage_zero_zero_le (R := c * n₁ * n₂) hb₀ hb
    · simpa [B, hf] using reducedModulusAverage_zeroDeterminant_le (R := c * n₁ * n₂) hf hb₀ hb
  have hPair (n₁ : ℕ) (h₁ : n₁ ∈ I) :
      (∑ n₂ ∈ I, (1 + 2 * L * (n₁.gcd n₂ : ℝ))) ≤ (N : ℝ) * (1 + 2 * L * D) := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, ← mul_sum]
    have hc := residual_card_le hI
    have hg := residual_sum_gcd_le hI ((mem_Icc.mp (hI h₁)).1) (hD n₁ h₁)
    nlinarith only [hc, mul_le_mul_of_nonneg_left hg (show 0 ≤ 2 * L by positivity)]
  have hPairs : (∑ n₁ ∈ I, ∑ n₂ ∈ I, (1 + 2 * L * (n₁.gcd n₂ : ℝ))) ≤
      (N : ℝ) ^ 2 * (1 + 2 * L * D) := calc
    _ ≤ ∑ _n₁ ∈ I, (N : ℝ) * (1 + 2 * L * D) := sum_le_sum hPair
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, pow_two, mul_assoc (N : ℝ) (N : ℝ)]
      exact mul_le_mul_of_nonneg_right (residual_card_le hI) (by positivity)
  calc
    _ ≤ ∑ n₁ ∈ I, ∑ n₂ ∈ I, ((1 + 2 * L * (n₁.gcd n₂ : ℝ)) * U) * B :=
      sum_le_sum (fun n₁ h₁ => sum_le_sum (fun n₂ h₂ => hInner n₁ n₂ h₁ h₂))
    _ ≤ _ := by
      simp_rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPairs hU) hB

/-- At zero numerator frequency, summing the nonzero determinants uses the
full pair count rather than a separate maximum fiber count for each one. -/
theorem sum_norm_zeroFrequency_nonzeroDeterminants_le {M c K N : ℕ} {I : Finset ℕ} {U T : ℝ}
    (hI : I ⊆ Icc 1 N) (hU : 0 ≤ U) (hT : 0 ≤ T)
    (D : ℕ → ℕ → Finset ℤ) (W : ℕ → ℕ → (ℤ × ℤ) → ℕ → ℂ)
    (hτ : ∀ n₁ ∈ I, ∀ n₂ ∈ I, ∀ d ∈ (D n₁ n₂).erase 0, (d.natAbs.divisors.card : ℝ) ≤ T)
    (hW : ∀ n₁ ∈ I, ∀ n₂ ∈ I, ∀ p ∈ shortNumerators K ×ˢ shortNumerators K,
      ∀ h ∈ Icc 1 M, ‖W n₁ n₂ p h‖ ≤ U) :
    (∑ n₁ ∈ I, ∑ n₂ ∈ I, ∑ d ∈ (D n₁ n₂).erase 0,
      ‖determinantModulusSum M (c * n₁ * n₂) K n₁ n₂ 0 d (W n₁ n₂)‖) ≤
      (N : ℝ) ^ 2 * (2 * (K : ℝ) + 1) ^ 2 * U * (M * T) := by
  let B : ℝ := (2 * (K : ℝ) + 1) ^ 2 * U * (M * T)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hInner (n₁ n₂ : ℕ) (h₁ : n₁ ∈ I) (h₂ : n₂ ∈ I) :
      (∑ d ∈ (D n₁ n₂).erase 0, ‖determinantModulusSum M (c * n₁ * n₂) K n₁ n₂ 0 d (W n₁ n₂)‖) ≤ B := by
    have hOne (d : ℤ) (hd : d ∈ (D n₁ n₂).erase 0) :
        ‖determinantModulusSum M (c * n₁ * n₂) K n₁ n₂ 0 d (W n₁ n₂)‖ ≤
          ((determinantFiber K n₁ n₂ d).card * U) * (M * T) := by
      unfold determinantModulusSum
      refine (reducedModulusAverage_zeroFrequency_le (ne_of_mem_erase hd)
        (U := (determinantFiber K n₁ n₂ d).card * U) (by positivity)
        (fun h hh => norm_determinantCoeff_le (fun p hp => hW n₁ h₁ n₂ h₂ p hp h hh) d)).trans ?_
      gcongr
      exact hτ n₁ h₁ n₂ h₂ d hd
    calc
      _ ≤ ∑ d ∈ (D n₁ n₂).erase 0, ((determinantFiber K n₁ n₂ d).card * U) * (M * T) :=
        sum_le_sum hOne
      _ ≤ B := by
        simp_rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (sum_determinantFiber_card_le K n₁ n₂ _) hU) (by positivity)
  calc
    _ ≤ ∑ _n₁ ∈ I, ∑ _n₂ ∈ I, B := sum_le_sum (fun n₁ h₁ => sum_le_sum (fun n₂ h₂ => hInner n₁ n₂ h₁ h₂))
    _ = (I.card : ℝ) ^ 2 * B := by simp only [sum_const, nsmul_eq_mul, pow_two, mul_assoc]
    _ ≤ _ := by
      have hc := pow_le_pow_left₀ (Nat.cast_nonneg I.card) (residual_card_le hI) 2
      exact (mul_le_mul_of_nonneg_right hc hB).trans_eq (by dsimp [B]; ring)

end

end Goldbach.DS7
