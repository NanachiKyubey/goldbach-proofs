import Goldbach.DoubleSieve7Modulus
import Goldbach.DoubleSieve7DeterminantOpening
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Data.Nat.Choose.Sum

namespace Goldbach.DS7

open Finset Function DS5Plan
open scoped ContDiff

noncomputable section

private theorem le_smooth_order (j : ℕ) : (j : ℕ∞ω) ≤ ∞ := by
  exact_mod_cast (show (j : ℕ∞) ≤ (⊤ : ℕ∞) from le_top)

/-- A fixed cost for multiplying by the coefficient cutoff and rescaling
the period from four to one, through the ten orders used for the modes. -/
theorem rescaledModulusWeight_derivative_budget :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : ℝ → ℂ) (U : ℝ), 0 ≤ U → ContDiff ℝ ∞ F →
      (∀ j ≤ (10 : ℕ), ∀ u ∈ Set.Icc (0 : ℝ) 4, ‖iteratedFDeriv ℝ j F u‖ ≤ U) →
      ∀ j ≤ (10 : ℕ), ∀ v ∈ Set.Icc (0 : ℝ) 1,
        ‖iteratedFDeriv ℝ j (rescaledModulusWeight F) v‖ ≤ C * U := by
  let L := ContinuousLinearMap.toSpanSingleton ℝ (4 : ℝ)
  have hL (v : ℝ) : L v = 4 * v := by simp [L, mul_comm]
  let χ (v : ℝ) := (coefficientCutoff (L v) : ℂ)
  have hχ : ContDiff ℝ ∞ χ := (Complex.ofRealCLM.contDiff.comp coefficientCutoff_smooth).comp L.contDiff
  have hCut (j : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ v ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ j χ v‖ ≤ B := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hχ.continuous_iteratedFDeriv (le_smooth_order j)).continuousOn
    exact ⟨max 0 B, le_max_left _ _, fun _ hv => (hB _ hv).trans (le_max_right _ _)⟩
  choose B hB using hCut
  let D := 1 + ∑ j ∈ range 11, B j
  have hD : 0 < D := add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg (fun j _ => (hB j).1))
  refine ⟨D * 4 ^ (10 : ℕ) * 2 ^ (10 : ℕ), by positivity, ?_⟩
  intro F U hU hF hBound j hj v hv
  have hvL : L v ∈ Set.Icc (0 : ℝ) 4 := by rw [hL]; exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have he : rescaledModulusWeight F = fun v => χ v * (F ∘ L) v := by funext v; simp [χ, rescaledModulusWeight, hL]
  have hF₀ (i : ℕ) (hi : i ≤ 10) : ‖iteratedFDeriv ℝ i (F ∘ L) v‖ ≤ U * 4 ^ (10 : ℕ) := by
    rw [L.iteratedFDeriv_comp_right hF v (le_smooth_order i)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [prod_const, card_univ, Fintype.card_fin, L, ContinuousLinearMap.norm_toSpanSingleton,
      Real.norm_ofNat]
    exact mul_le_mul (hBound i hi _ hvL) (pow_le_pow_right₀ (by norm_num) hi) (by positivity) hU
  have hχ₀ (i : ℕ) (hi : i ≤ 10) : ‖iteratedFDeriv ℝ i χ v‖ ≤ D :=
    ((hB i).2 v hv).trans ((single_le_sum (fun j _ => (hB j).1)
      (mem_range.mpr (by omega : i < 11))).trans (le_add_of_nonneg_left zero_le_one))
  rw [he]
  calc
    _ ≤ ∑ i ∈ range (j + 1), (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i χ v‖ *
        ‖iteratedFDeriv ℝ (j - i) (F ∘ L) v‖ :=
      norm_iteratedFDeriv_mul_le hχ (hF.comp L.contDiff) v (le_smooth_order j)
    _ ≤ ∑ i ∈ range (j + 1), (j.choose i : ℝ) * D * (U * 4 ^ (10 : ℕ)) := by
      refine sum_le_sum fun i hi => ?_
      have hi' := mem_range.mp hi
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hχ₀ i (by omega)) (Nat.cast_nonneg _))
        (hF₀ (j - i) (by omega)) (norm_nonneg _) (by positivity)
    _ = (2 : ℝ) ^ j * D * (U * 4 ^ (10 : ℕ)) := by
      rw [← sum_mul, ← sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ (2 : ℝ) ^ (10 : ℕ) * D * (U * 4 ^ (10 : ℕ)) := by gcongr; norm_num
    _ = _ := by ring

/-- The coefficient of a signed determinant before separating modulus modes. -/
def determinantModulusCoeff (K n₁ n₂ : ℕ) (W : (ℤ × ℤ) → ℝ → ℂ) (d : ℤ) (u : ℝ) : ℂ :=
  determinantCoeff K n₁ n₂ (fun p => W p u) d

/-- The mode vectors on either sign of a determinant dyad satisfy the
same lattice-line Euclidean budget, times the summable Fourier decay. -/
theorem determinantModulus_modes :
    ∃ C : ℝ, 0 < C ∧ ∀ (K n₁ n₂ : ℕ) (W : (ℤ × ℤ) → ℝ → ℂ) (U J : ℝ) (s : ℤ),
      0 < n₁ → 0 ≤ U → s ≠ 0 →
      (∀ p ∈ shortNumerators K ×ˢ shortNumerators K, ContDiff ℝ ∞ (W p)) →
      (∀ p ∈ shortNumerators K ×ˢ shortNumerators K, ∀ j ≤ (10 : ℕ), ∀ u ∈ Set.Icc (0 : ℝ) 4,
        ‖iteratedFDeriv ℝ j (W p) u‖ ≤ U) →
      let γ := fun j : ℕ => determinantModulusCoeff K n₁ n₂ W (s * (j : ℤ))
      let Γ := fun l j => modulusFourierCoeff (γ j) l
      (∀ j ∈ determinantDyad J, ∀ u ∈ Set.Icc (1 / 2 : ℝ) (5 / 2),
        HasSum (fun l : ℤ => Γ l j * modulusPhase (((l : ℝ) / 4) * u)) (γ j u)) ∧
      ∀ l, Real.sqrt (∑ j ∈ determinantDyad J, ‖Γ l j‖ ^ 2) ≤
        (C * U * Real.sqrt ((1 + 2 * K * n₁.gcd n₂ / n₁) * (2 * K + 1) ^ 2)) * modulusModeDecay l := by
  obtain ⟨C, hC, hCut⟩ := rescaledModulusWeight_derivative_budget
  refine ⟨C, hC, ?_⟩
  intro K n₁ n₂ W U J s hn₁ hU hs hW hD γ Γ
  let N (j : ℕ) : ℝ := (determinantFiber K n₁ n₂ (s * (j : ℤ))).card
  have hN (j) : 0 ≤ N j := Nat.cast_nonneg _
  have hg (j : ℕ) : ContDiff ℝ ∞ (γ j) :=
    ContDiff.sum fun p hp => hW p (mem_filter.mp hp).1
  have hBound (j i : ℕ) (hi : i ≤ 10) (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
      ‖iteratedFDeriv ℝ i (rescaledModulusWeight (γ j)) v‖ ≤ C * (N j * U) := by
    apply hCut (γ j) (N j * U) (mul_nonneg (hN j) hU) (hg j) _ i hi v hv
    intro k hk u hu
    unfold γ determinantModulusCoeff determinantCoeff
    rw [iteratedFDeriv_fun_sum_apply (u := determinantFiber K n₁ n₂ (s * (j : ℤ))) (f := W) (x := u) (n := k)
      (fun p hp =>
      ((hW p (mem_filter.mp hp).1).of_le (le_smooth_order k)).contDiffAt)]
    exact (norm_sum_le_of_le _ fun p hp => hD p (mem_filter.mp hp).1 k hk u hu).trans_eq
      (by rw [sum_const, nsmul_eq_mul]; rfl)
  refine ⟨fun j _ u hu => modulusFourier_hasSum hu (hg j) (hBound j), ?_⟩
  intro l
  let D := (determinantDyad J).image (fun j : ℕ => s * (j : ℤ))
  have hinj : Injective (fun j : ℕ => s * (j : ℤ)) := fun i j hij => by
    have h := mul_left_cancel₀ hs hij
    exact_mod_cast h
  let B : ℝ := (1 + 2 * K * n₁.gcd n₂ / n₁) * (2 * K + 1) ^ 2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hN₂ : (∑ j ∈ determinantDyad J, N j ^ 2) ≤ B := by
    have h := sum_norm_determinantCoeff_sq_le (K := K) (n₂ := n₂) (W := fun _ => (1 : ℂ)) (U := 1)
      hn₁ (fun _ _ => by simp) D
    simp only [determinantCoeff, sum_const, nsmul_eq_mul, mul_one, Complex.norm_natCast, one_pow] at h
    have he : (∑ j ∈ determinantDyad J, N j ^ 2) =
        ∑ d ∈ D, ((determinantFiber K n₁ n₂ d).card : ℝ) ^ 2 := by
      dsimp only [D]
      rw [sum_image hinj.injOn]
    exact he.trans_le h
  let L := C * U * modulusModeDecay l
  have hL : 0 ≤ L := by dsimp [L]; exact mul_nonneg (mul_nonneg hC.le hU) (modulusModeDecay_nonneg _)
  have hγ (j : ℕ) : ‖Γ l j‖ ≤ N j * L :=
    (modulusFourierCoeff_le (hg j) (hBound j) l).trans_eq (by dsimp [L]; ring)
  have hmass : (∑ j ∈ determinantDyad J, ‖Γ l j‖ ^ 2) ≤ B * L ^ 2 := calc
    _ ≤ ∑ j ∈ determinantDyad J, N j ^ 2 * L ^ 2 := by
      refine sum_le_sum fun j _ => ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hγ j) _
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hN₂ (sq_nonneg _)
  calc
    _ ≤ Real.sqrt (B * L ^ 2) := Real.sqrt_le_sqrt hmass
    _ = _ := by rw [Real.sqrt_mul hB, Real.sqrt_sq hL]; dsimp [L, B]; ring

/-- The product in the opened square keeps the same derivative scale.
Complex conjugation is a real linear isometry. -/
theorem norm_modulus_product_derivative_le {F G : ℝ → ℂ} {u T B C : ℝ} {j : ℕ}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (hT : 0 ≤ T) (hB : 0 ≤ B)
    (hF₀ : ∀ i ≤ j, ‖iteratedFDeriv ℝ i F u‖ ≤ B * T ^ i)
    (hG₀ : ∀ i ≤ j, ‖iteratedFDeriv ℝ i G u‖ ≤ C * T ^ i) :
    ‖iteratedFDeriv ℝ j (fun v => F v * (starRingEnd ℂ) (G v)) u‖ ≤
      (2 : ℝ) ^ j * (B * C) * T ^ j := by
  let L := (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  have hGc : ContDiff ℝ ∞ (L ∘ G) := L.contDiff.comp hG
  have hG' (i : ℕ) (hi : i ≤ j) : ‖iteratedFDeriv ℝ i (L ∘ G) u‖ ≤ C * T ^ i := calc
    _ ≤ ‖L‖ * ‖iteratedFDeriv ℝ i G u‖ :=
      L.norm_iteratedFDeriv_comp_left hG.contDiffAt (le_smooth_order i)
    _ ≤ _ := by dsimp [L]; rw [Complex.conjCLE_norm, one_mul]; exact hG₀ i hi
  change ‖iteratedFDeriv ℝ j (fun v => F v * (L ∘ G) v) u‖ ≤ _
  calc
    _ ≤ ∑ i ∈ range (j + 1), (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i F u‖ *
        ‖iteratedFDeriv ℝ (j - i) (L ∘ G) u‖ := norm_iteratedFDeriv_mul_le hF hGc u (le_smooth_order j)
    _ ≤ ∑ i ∈ range (j + 1), (j.choose i : ℝ) * (B * T ^ i) * (C * T ^ (j - i)) := by
      refine sum_le_sum fun i hi => ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hF₀ i (by have := mem_range.mp hi; omega))
        (Nat.cast_nonneg _)) (hG' (j - i) (Nat.sub_le _ _)) (norm_nonneg _) (by positivity)
    _ = ∑ i ∈ range (j + 1), (j.choose i : ℝ) * (B * C) * T ^ j := by
      refine sum_congr rfl fun i hi => ?_
      calc
        _ = (j.choose i : ℝ) * (B * C) * (T ^ i * T ^ (j - i)) := by ring
        _ = _ := by rw [← pow_add, Nat.add_sub_of_le (by have := mem_range.mp hi; omega)]
    _ = _ := by rw [← sum_mul, ← sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]

/-- Convert the exact lattice-line factor to the common short scale. -/
theorem determinantMode_factor_le {K n₁ n₂ : ℕ} {F L : ℝ} (hF : 1 ≤ F) (hL : 0 ≤ L)
    (h₁ : F ≤ (n₁ : ℝ)) (hK : (K : ℝ) ≤ L * F) :
    Real.sqrt ((1 + 2 * K * n₁.gcd n₂ / n₁) * (2 * K + 1) ^ 2) ≤
      (2 * L + 1) * F * Real.sqrt (1 + 2 * L) * Real.sqrt (n₁.gcd n₂ : ℝ) := by
  let g := (n₁.gcd n₂ : ℝ)
  have hn : (0 : ℝ) < n₁ := zero_lt_one.trans_le (hF.trans h₁)
  have hg : 1 ≤ g := Nat.one_le_cast.mpr (Nat.gcd_pos_of_pos_left _ (Nat.cast_pos.mp hn))
  have hRatio : (K : ℝ) / n₁ ≤ L := by
    apply (div_le_iff₀ hn).mpr
    exact hK.trans (mul_le_mul_of_nonneg_left h₁ hL)
  have hfib : 1 + 2 * K * g / n₁ ≤ (1 + 2 * L) * g := by
    rw [show 2 * (K : ℝ) * g / n₁ = (2 * g) * ((K : ℝ) / n₁) by ring]
    have h := mul_le_mul_of_nonneg_left hRatio (by dsimp [g]; positivity : 0 ≤ 2 * g)
    linarith only [h, hg]
  have hcount : 2 * (K : ℝ) + 1 ≤ (2 * L + 1) * F := by linarith only [hK, hF]
  change Real.sqrt ((1 + 2 * K * g / n₁) * (2 * K + 1) ^ 2) ≤ _
  calc
    _ ≤ Real.sqrt (((1 + 2 * L) * g) * ((2 * L + 1) * F) ^ 2) := by
      apply Real.sqrt_le_sqrt
      exact mul_le_mul hfib (pow_le_pow_left₀ (by positivity) hcount 2) (sq_nonneg _) (by dsimp [g]; positivity)
    _ = _ := by
      rw [Real.sqrt_mul (by dsimp [g]; positivity : 0 ≤ (1 + 2 * L) * g),
        Real.sqrt_mul (by positivity : 0 ≤ 1 + 2 * L), Real.sqrt_sq (by positivity)]
      dsimp [g]
      ring

end

end Goldbach.DS7
