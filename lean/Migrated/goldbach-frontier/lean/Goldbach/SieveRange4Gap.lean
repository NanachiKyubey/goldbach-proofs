import Goldbach.SieveRange4GapAuxModel
import Goldbach.SieveRange4GapAuxLevels
import Batteries.Tactic.OpenPrivate

/-! # Stage 4 (θ = 1/7), module G

The five abstract contracts of `SieveRange4Defs`, section G:
`sr4_model_coefficient_of` and `sr4_failure_gap_of` (in `SieveRange4GapAuxModel`), and
`sr4_weight_norm_of`, `sr4_mixed_test_of` and `sr4_usable_mass_of` below. Every premise is part
of the interface itself; no other stage-4 module is assumed. -/

namespace Goldbach

open Finset
open PowerSavingShell (one_le_x one_le_L)
open SieveRangeShell (full_grid_parseval grid_pos target_fourier_eq target_fourier_le eps_pos)
open SieveRangeGap (log_X_le_L)
open scoped Classical

noncomputable section

namespace SieveRange4Gap

lemma targets_support {X : ℕ} {p : SRParams4} {A : Finset ℕ} (hA : sr4Targets X p A) :
    A ⊆ Icc X (Y X) := by
  intro n hn
  exact mem_Icc.mpr (Exc.mem_sumFailures.mp (hA.1 hn)).1

lemma mixed_nonneg (W : SR4Weight) (X : ℕ) (p : SRParams4) (k : ℕ) : 0 ≤ sr4Mixed W X p k :=
  mul_nonneg (norm_nonneg _) (norm_nonneg _)

lemma mixed_avg_sq_le {W : SR4Weight} {X : ℕ} {p : SRParams4} {E : Finset ℕ}
    (hE : E ⊆ grid (P X)) :
    srAvg X E (sr4Mixed W X p) ^ 2 ≤
      gridMean (P X) E (srF₀ X p.primeSide) * gridMean (P X) (grid (P X)) (sr4What W X) := by
  let f (k : ℕ) := ‖srF₀ X p.primeSide (α_k X k)‖
  let w (k : ℕ) := ‖sr4What W X (α_k X k)‖
  change ((∑ k ∈ E, f k * w k) / (P X : ℝ)) ^ 2 ≤
    ((∑ k ∈ E, f k ^ 2) / (P X : ℝ)) * ((∑ k ∈ grid (P X), w k ^ 2) / (P X : ℝ))
  rw [div_pow, ← mul_div_mul_comm, ← pow_two]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact (sum_mul_sq_le_sq_mul_sq E f w).trans
    (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hE (fun _ _ _ => sq_nonneg _))
      (sum_nonneg fun _ _ => sq_nonneg _))

lemma discarded_mixed_le {W : SR4Weight} {X : ℕ} {p : SRParams4} {E : Finset ℕ} {b : ℝ}
    (hx : 0 < x X) (hL : 0 < L X) (hb : 0 < b) (hE : E ⊆ grid (P X))
    (hWhat : gridMean (P X) (grid (P X)) (sr4What W X) ≤ 14000 ^ 2 * x X * L X ^ 2)
    (hF : gridMean (P X) E (srF₀ X p.primeSide) ≤ b ^ 2 * x X / (14000 ^ 2 * L X ^ 2)) :
    srAvg X E (sr4Mixed W X p) ≤ b * x X := by
  apply le_of_sq_le_sq _ (mul_nonneg hb.le hx.le)
  calc
    _ ≤ _ := mixed_avg_sq_le hE
    _ ≤ (b ^ 2 * x X / (14000 ^ 2 * L X ^ 2)) * (14000 ^ 2 * x X * L X ^ 2) :=
      mul_le_mul hF hWhat (Rows.gridMean_nonneg _ _ _) (by positivity)
    _ = _ := by field_simp [hL.ne']

end SieveRange4Gap

open SieveRange4Gap

/-- Parseval, the support and the pointwise bound `|W| ≤ 14000 log X` from `sr4Signs`. -/
theorem sr4_weight_norm_of : sr4_weight_norm := by
  intro W hSigns
  obtain ⟨Xs, hXs, hSign⟩ := hSigns
  refine ⟨Xs, hXs, ?_⟩
  intro X hX
  have hX1 : 1 ≤ X := by omega
  have hIY : srI X ⊆ Icc 1 (Y X) := by
    intro n hn
    have := mem_Ioc.mp hn
    exact mem_Icc.mpr ⟨by omega, by unfold Y; omega⟩
  have hCardN : (srI X).card ≤ X := by
    rw [srI, Nat.card_Ioc]
    omega
  have hCard : ((srI X).card : ℝ) ≤ x X := by
    unfold x
    exact_mod_cast hCardN
  unfold sr4What
  calc
    _ = ∑ n ∈ Icc 1 (Y X), ‖sr4WC W X n‖ ^ 2 := full_grid_parseval X _
    _ = ∑ n ∈ srI X, ‖sr4WC W X n‖ ^ 2 :=
      (sum_subset hIY (fun n _ hn => by simp [sr4WC, (hSign X hX n).1 hn])).symm
    _ ≤ ∑ _n ∈ srI X, (14000 * L X) ^ 2 := by
      refine sum_le_sum fun n _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [sr4WC, Complex.norm_real, Real.norm_eq_abs]
      exact (hSign X hX n).2.1.trans
        (mul_le_mul_of_nonneg_left (log_X_le_L hX1) (by norm_num))
    _ = ((srI X).card : ℝ) * (14000 * L X) ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ x X * (14000 * L X) ^ 2 := mul_le_mul_of_nonneg_right hCard (sq_nonneg _)
    _ = _ := by ring

/-- The failure gap supplies a signed test against the target Fourier transform. -/
theorem sr4_mixed_test_of : sr4_mixed_test := by
  intro W c hGap H p
  obtain ⟨X₁, hX₁, hGapAt⟩ := hGap H p
  refine ⟨X₁, hX₁, ?_⟩
  intro X hX A hA
  let coeff (n : ℕ) := addCount (sr4WC W X) (srf₀ X p.primeSide) (Y X) n
  let test (k : ℕ) := sr4What W X (α_k X k) * srF₀ X p.primeSide (α_k X k) *
    (starRingEnd ℂ) (gridFourier (Aℤ A) (P X) k)
  have hFourier : ∑ k ∈ grid (P X), test k = (P X : ℂ) * ∑ n ∈ A, coeff n := by
    calc
      _ = ∑ k ∈ grid (P X), ∑ n ∈ A, sr4What W X (α_k X k) * srF₀ X p.primeSide (α_k X k) *
          e (-(n : ℝ) * α_k X k) := by
        refine sum_congr rfl fun k _ => ?_
        simp only [test, target_fourier_eq, srAhat, map_sum, Fourier.conj_e, neg_mul, mul_sum]
      _ = ∑ n ∈ A, ∑ k ∈ grid (P X), sr4What W X (α_k X k) * srF₀ X p.primeSide (α_k X k) *
          e (-(n : ℝ) * α_k X k) := sum_comm
      _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun n hn => ?_
        have hnY := (mem_Icc.mp (targets_support hA hn)).2
        have hP := PowerSavingShell.twice_Y_lt_P X
        exact sr_mixed_inversion_of (sr4WC W X) (srf₀ X p.primeSide) (Y X) (P X) n hP (by omega)
  have hCoeff : (∑ n ∈ A, coeff n).re ≤ m A * (-(c * x X / 16)) := by
    rw [Complex.re_sum]
    exact (sum_le_sum (fun n hn => hGapAt X hX n (hA.1 hn))).trans_eq
      (by simp [m, nsmul_eq_mul])
  unfold srAvg
  apply (le_div_iff₀ (grid_pos X)).mpr
  calc
    _ ≤ -(∑ k ∈ grid (P X), test k).re := by
      rw [hFourier, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
      nlinarith only [mul_le_mul_of_nonneg_left hCoeff (grid_pos X).le]
    _ = ∑ k ∈ grid (P X), -(test k).re := by rw [Complex.re_sum, sum_neg_distrib]
    _ ≤ _ := by
      refine sum_le_sum fun k _ => ?_
      simpa only [test, sr4Mixed, norm_mul, Complex.norm_conj,
        mul_comm ‖sr4What W X (α_k X k)‖ ‖srF₀ X p.primeSide (α_k X k)‖] using
        (neg_le_abs (test k).re).trans (Complex.abs_re_le_norm (test k))

open private avg_le avg_filter_add eventually_L_ge from Goldbach.SieveRangeShell

/-- After the three spectral losses, the usable set keeps the mixed mass `c x / 32`. -/
theorem sr4_usable_mass_of : sr4_usable_mass := by
  intro W c hc hNorm hTestW H p
  let b := c / 96
  have hb : 0 < b := div_pos hc (by norm_num)
  obtain ⟨Xt, hXt, hTestAt⟩ := hTestW H p
  obtain ⟨Xn, _, hNormAt⟩ := sr_global_norms_of sr_signs_of p.primeSide
  obtain ⟨Xw, _, hWeightAt⟩ := hNorm
  obtain ⟨Xl, _, hLowAt⟩ := sr_low_arc_of H p.primeSide
  obtain ⟨Xe, _, hEnergyAt⟩ := sr_level_energy_of (srEps p.primeSide) (eps_pos p.primeSide)
  obtain ⟨Xg, _, hLogAt⟩ := eventually_L_ge (28000 / b)
  obtain ⟨Xb, _, hBudget⟩ := ps_log_budget_of (8 * 14000 ^ 2 / b ^ 2) (1 / 100) 12 (by norm_num)
  let X₁ := max Xt (max Xn (max Xw (max Xl (max Xe (max Xg Xb)))))
  refine ⟨X₁, hXt.trans (le_max_left _ _), fun X hX A hA => ?_⟩
  dsimp only [X₁] at hX
  have hX3 : 3 ≤ X := by omega
  have hX1 : 1 ≤ X := by omega
  have hx := zero_lt_one.trans_le (one_le_x hX1)
  have hL : 0 < L X := zero_lt_one.trans_le (one_le_L hX1)
  have hη : 0 < srEta X := by unfold srEta; positivity
  have hCard : x X ^ p.a ≤ m A := by rw [m, hA.2]; exact Nat.le_ceil _
  have hm := (Real.rpow_pos_of_pos hx _).trans_le hCard
  have hNonempty : A.Nonempty := card_pos.mp (Nat.cast_pos.mp hm)
  have hCount := sr_spectrum_size_of X A hX3 hNonempty (targets_support hA)
  have hBmin : 1 ≤ srBmin X p.primeSide :=
    Real.one_le_rpow (one_le_x hX1) (by rw [nu_eq p]; norm_num)
  have hF := (hNormAt X (by omega)).1
  have hWhat := hWeightAt X (by omega)
  let test (k : ℕ) := sr4Mixed W X p k * (‖gridFourier (Aℤ A) (P X) k‖ / m A)
  have hTest : c * x X / 16 ≤ srAvg X (grid (P X)) test := by
    apply (mul_le_mul_iff_left₀ hm).mp
    calc
      _ = c * x X * m A / 16 := by ring
      _ ≤ _ := hTestAt X (by omega) A hA
      _ = _ := by
        unfold srAvg
        rw [div_mul_eq_mul_div, sum_mul]
        congr 1
        refine sum_congr rfl fun k _ => ?_
        dsimp only [test]
        rw [mul_assoc, div_mul_cancel₀ _ hm.ne']
  have hTest_le (k : ℕ) : test k ≤ sr4Mixed W X p k :=
    (mul_le_mul_of_nonneg_left ((div_le_one hm).mpr (target_fourier_le X A k))
      (mixed_nonneg W X p k)).trans_eq (mul_one _)
  let outside := (grid (P X)).filter fun k => ¬ srEta X * m A ≤ ‖gridFourier (Aℤ A) (P X) k‖
  let low := (srSpec X A).filter fun k => ¬ srBmin X p.primeSide ≤ B_k X k
  let upper := srUpper X A (srBmin X p.primeSide)
  let small := upper.filter fun k =>
    ¬ 2 * srEnvelope X p.primeSide k < ‖srF₀ X p.primeSide (α_k X k)‖
  have hSpecGrid : srSpec X A ⊆ grid (P X) := filter_subset _ _
  have hUpperGrid : upper ⊆ grid (P X) := (filter_subset _ _).trans hSpecGrid
  have hOutsideGrid : outside ⊆ grid (P X) := filter_subset _ _
  have hOutside : srAvg X outside test ≤ b * x X := by
    have hMixed : srAvg X outside (sr4Mixed W X p) ≤ 28000 * x X * L X ^ 2 := by
      apply le_of_sq_le_sq _ (by positivity)
      have hFout := (Rows.gridMean_mono (P X) hOutsideGrid (srF₀ X p.primeSide)).trans hF
      exact (mixed_avg_sq_le hOutsideGrid).trans
        ((mul_le_mul hFout hWhat (Rows.gridMean_nonneg _ _ _) (by positivity)).trans_eq
          (by ring))
    have hlog : 28000 / b ≤ L X ^ 3 := (hLogAt X (by omega)).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ (one_le_L hX1) (by decide : 1 ≤ 3))
    calc
      _ ≤ srAvg X outside (fun k => srEta X * sr4Mixed W X p k) := by
        refine avg_le fun k hk => ?_
        have hNorm : ‖gridFourier (Aℤ A) (P X) k‖ / m A ≤ srEta X :=
          (div_le_iff₀ hm).mpr (lt_of_not_ge (mem_filter.mp hk).2).le
        exact (mul_le_mul_of_nonneg_left hNorm (mixed_nonneg W X p k)).trans_eq (mul_comm _ _)
      _ = srEta X * srAvg X outside (sr4Mixed W X p) := by
        rw [srAvg, srAvg, ← mul_sum, mul_div_assoc]
      _ ≤ srEta X * (28000 * x X * L X ^ 2) := mul_le_mul_of_nonneg_left hMixed hη.le
      _ = 28000 * x X / L X ^ 3 := by unfold srEta; field_simp [hL.ne']
      _ ≤ _ := by
        apply (div_le_iff₀ (pow_pos hL 3)).mpr
        nlinarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hb).mp hlog) hx.le]
  have hbudget : (8 * 14000 ^ 2 / b ^ 2) * L X ^ 12 ≤ x X ^ (1 / 100 : ℝ) := by
    simpa only [abs_of_pos (show 0 < 8 * 14000 ^ 2 / b ^ 2 by positivity)] using
      hBudget X (by omega)
  have hEnergyBudget : 8 * x X * L X ^ 10 / x X ^ (1 / 100 : ℝ) ≤
      b ^ 2 * x X / (14000 ^ 2 * L X ^ 2) := by
    apply (div_le_div_iff₀ (Real.rpow_pos_of_pos hx _) (by positivity)).mpr
    calc
      _ = ((8 * 14000 ^ 2 / b ^ 2) * L X ^ 12) * (b ^ 2 * x X) := by
        field_simp [hb.ne']
      _ ≤ x X ^ (1 / 100 : ℝ) * (b ^ 2 * x X) :=
        mul_le_mul_of_nonneg_right hbudget (by positivity)
      _ = _ := mul_comm _ _
  have hLowEnergy : gridMean (P X) low (srF₀ X p.primeSide) ≤
      b ^ 2 * x X / (14000 ^ 2 * L X ^ 2) :=
    (low_arc_mean_le hX3 (low_margin p) hCard hCount (hLowAt X (by omega))).trans
      ((div_le_div_of_nonneg_right (by
          nlinarith only [mul_nonneg hx.le (pow_nonneg hL.le 10)]) (by positivity)).trans
        hEnergyBudget)
  have hSmallEnergy : gridMean (P X) small (srF₀ X p.primeSide) ≤
      b ^ 2 * x X / (14000 ^ 2 * L X ^ 2) :=
    (small_envelope_mean_le hX1 (small_margin p) (target_margin p) hCard
      (hEnergyAt X (by omega) A hNonempty (targets_support hA) _ hBmin)).trans hEnergyBudget
  have hLowLoss : srAvg X low test ≤ b * x X :=
    (avg_le fun k _ => hTest_le k).trans
      (discarded_mixed_le hx hL hb ((filter_subset _ _).trans hSpecGrid) hWhat hLowEnergy)
  have hSmallLoss : srAvg X small test ≤ b * x X :=
    (avg_le fun k _ => hTest_le k).trans
      (discarded_mixed_le hx hL hb ((filter_subset _ _).trans hUpperGrid) hWhat hSmallEnergy)
  have hSplitSpec : srAvg X (srSpec X A) test + srAvg X outside test =
      srAvg X (grid (P X)) test :=
    avg_filter_add X _ _ (fun k => srEta X * m A ≤ ‖gridFourier (Aℤ A) (P X) k‖)
  have hSplitUpper : srAvg X upper test + srAvg X low test = srAvg X (srSpec X A) test :=
    avg_filter_add X _ _ (fun k => srBmin X p.primeSide ≤ B_k X k)
  have hSplitUsable : srAvg X (srUsable X p.primeSide A) test + srAvg X small test =
      srAvg X upper test :=
    avg_filter_add X _ _
      (fun k => 2 * srEnvelope X p.primeSide k < ‖srF₀ X p.primeSide (α_k X k)‖)
  have hUsableBound := avg_le (X := X) (E := srUsable X p.primeSide A) (fun k _ => hTest_le k)
  dsimp only [b] at hOutside hLowLoss hSmallLoss
  linarith only [hTest, hOutside, hLowLoss, hSmallLoss, hSplitSpec, hSplitUpper, hSplitUsable,
    hUsableBound]

/-- Optional convenience: the module-G chain at the physical weight, with the mean constant
`1/1250` of `sr4_mean`. Only the allowed stage-4 inputs `sr4_signs`, `sr4_classes` and
`sr4_mean` enter. -/
theorem sr4_physical_shell_of (hSigns : sr4_signs) (hClasses : sr4_classes) (hMean : sr4_mean) :
    sr4Model sr4W ∧ sr4Gap sr4W (1 / 1250) ∧ sr4Norm sr4W ∧ sr4Test sr4W (1 / 1250) ∧
      sr4Usable sr4W (1 / 1250) := by
  have hc : (0 : ℝ) < 1 / 1250 := by norm_num
  have hModel := sr4_model_coefficient_of sr4W hSigns hClasses
  have hGap := sr4_failure_gap_of sr4W (1 / 1250) hc hSigns hMean hModel
  have hNorm := sr4_weight_norm_of sr4W hSigns
  have hTest := sr4_mixed_test_of sr4W (1 / 1250) hGap
  exact ⟨hModel, hGap, hNorm, hTest, sr4_usable_mass_of sr4W (1 / 1250) hc hNorm hTest⟩

end
end Goldbach
