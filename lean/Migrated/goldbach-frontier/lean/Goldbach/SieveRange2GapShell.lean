import Goldbach.SieveRange2GapShellAuxGap
import Goldbach.SieveRange2GapShellAuxLevels
import Batteries.Tactic.OpenPrivate

/-! The full-grid Buchstab minorant norm, the mixed test and the mass on the usable shell. -/

namespace Goldbach

open Finset
open PowerSavingShell (one_le_x one_le_L)
open SieveRangeShell (full_grid_parseval grid_pos target_fourier_eq target_fourier_le eps_pos)
open SieveRangeGap (log_X_le_L)
open scoped Classical

noncomputable section

namespace SieveRange2GapShell

private lemma targets_support {X : ℕ} {p : SRParams2} {A : Finset ℕ} (hA : sr2Targets X p A) :
    A ⊆ Icc X (Y X) := by
  intro n hn
  exact mem_Icc.mpr (Exc.mem_sumFailures.mp (hA.1 hn)).1

private lemma mixed_nonneg (X : ℕ) (p : SRParams2) (k : ℕ) : 0 ≤ sr2Mixed X p k :=
  mul_nonneg (norm_nonneg _) (norm_nonneg _)

private lemma mixed_avg_sq_le {X : ℕ} {p : SRParams2} {E : Finset ℕ} (hE : E ⊆ grid (P X)) :
    srAvg X E (sr2Mixed X p) ^ 2 ≤
      gridMean (P X) E (srF₀ X p.primeSide) * gridMean (P X) (grid (P X)) (sr2What X p.t) := by
  let f (k : ℕ) := ‖srF₀ X p.primeSide (α_k X k)‖
  let w (k : ℕ) := ‖sr2What X p.t (α_k X k)‖
  change ((∑ k ∈ E, f k * w k) / (P X : ℝ)) ^ 2 ≤
    ((∑ k ∈ E, f k ^ 2) / (P X : ℝ)) * ((∑ k ∈ grid (P X), w k ^ 2) / (P X : ℝ))
  rw [div_pow, ← mul_div_mul_comm, ← pow_two]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact (sum_mul_sq_le_sq_mul_sq E f w).trans
    (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hE (fun _ _ _ => sq_nonneg _))
      (sum_nonneg fun _ _ => sq_nonneg _))

private lemma discarded_mixed_le {X : ℕ} {p : SRParams2} {E : Finset ℕ} {b : ℝ}
    (hx : 0 < x X) (hL : 0 < L X) (hb : 0 < b) (hE : E ⊆ grid (P X))
    (hWhat : gridMean (P X) (grid (P X)) (sr2What X p.t) ≤ 16 * x X * L X ^ 2)
    (hF : gridMean (P X) E (srF₀ X p.primeSide) ≤ b ^ 2 * x X / (16 * L X ^ 2)) :
    srAvg X E (sr2Mixed X p) ≤ b * x X := by
  apply le_of_sq_le_sq _ (mul_nonneg hb.le hx.le)
  calc
    _ ≤ _ := mixed_avg_sq_le hE
    _ ≤ (b ^ 2 * x X / (16 * L X ^ 2)) * (16 * x X * L X ^ 2) :=
      mul_le_mul hF hWhat (Rows.gridMean_nonneg _ _ _) (by positivity)
    _ = _ := by field_simp [hL.ne']

end SieveRange2GapShell

open SieveRange2GapShell

/-- Parseval and the length of the physical interval bound the minorant's square norm. -/
theorem sr2_weight_norm_of (hSigns : sr2_signs) : sr2_weight_norm := by
  intro t ht
  obtain ⟨Xs, _, hSign⟩ := hSigns t ht
  refine ⟨max 20 Xs, by omega, ?_⟩
  intro X hX
  have hX20 : 20 ≤ X := (le_max_left _ _).trans hX
  have hIY : srI X ⊆ Icc 1 (Y X) := by
    intro n hn
    have := mem_Ioc.mp hn
    exact mem_Icc.mpr ⟨by omega, by unfold Y; omega⟩
  have hCardN : 10 * (srI X).card ≤ 3 * X := by
    rw [srI, Nat.card_Ioc]
    omega
  have hCard : ((srI X).card : ℝ) ≤ 3 * x X / 10 := by
    have hCast : 10 * ((srI X).card : ℝ) ≤ 3 * x X := by
      unfold x
      exact_mod_cast hCardN
    linarith only [hCast]
  unfold sr2What
  calc
    _ = ∑ n ∈ Icc 1 (Y X), ‖sr2WC X t n‖ ^ 2 := full_grid_parseval X _
    _ = ∑ n ∈ srI X, ‖sr2WC X t n‖ ^ 2 :=
      (sum_subset hIY (fun n _ hn => by simp [sr2WC, sr2W, hn])).symm
    _ ≤ ∑ _n ∈ srI X, (7 * L X) ^ 2 := by
      refine sum_le_sum fun n _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [sr2WC, Complex.norm_real, Real.norm_eq_abs]
      exact (hSign X ((le_max_right _ _).trans hX) n).1.trans
        ((mul_le_mul_of_nonneg_right (weight_const_le ht.1) (Real.log_natCast_nonneg X)).trans
          (mul_le_mul_of_nonneg_left (log_X_le_L (by omega)) (by norm_num)))
    _ = ((srI X).card : ℝ) * (7 * L X) ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (3 * x X / 10) * (7 * L X) ^ 2 := mul_le_mul_of_nonneg_right hCard (sq_nonneg _)
    _ = (147 / 10) * (x X * L X ^ 2) := by ring
    _ ≤ 16 * (x X * L X ^ 2) :=
      mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg (Nat.cast_nonneg X) (sq_nonneg _))
    _ = _ := by ring

/-- The failure gap supplies a signed test against the target Fourier transform. -/
theorem sr2_mixed_test_of (hSigns : sr2_signs) (hMean : sr2_mean) (hPositive : sr2_positive) :
    sr2_mixed_test := by
  intro H p
  obtain ⟨X₁, hX₁, hGapAt⟩ := sr2_failure_gap_of hSigns hMean hPositive H p
  refine ⟨X₁, hX₁, ?_⟩
  intro X hX A hA
  let coeff (n : ℕ) := addCount (sr2WC X p.t) (srf₀ X p.primeSide) (Y X) n
  let test (k : ℕ) := sr2What X p.t (α_k X k) * srF₀ X p.primeSide (α_k X k) *
    (starRingEnd ℂ) (gridFourier (Aℤ A) (P X) k)
  have hFourier : ∑ k ∈ grid (P X), test k = (P X : ℂ) * ∑ n ∈ A, coeff n := by
    calc
      _ = ∑ k ∈ grid (P X), ∑ n ∈ A, sr2What X p.t (α_k X k) * srF₀ X p.primeSide (α_k X k) *
          e (-(n : ℝ) * α_k X k) := by
        refine sum_congr rfl fun k _ => ?_
        simp only [test, target_fourier_eq, srAhat, map_sum, Fourier.conj_e, neg_mul, mul_sum]
      _ = ∑ n ∈ A, ∑ k ∈ grid (P X), sr2What X p.t (α_k X k) * srF₀ X p.primeSide (α_k X k) *
          e (-(n : ℝ) * α_k X k) := sum_comm
      _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun n hn => ?_
        have hnY := (mem_Icc.mp (targets_support hA hn)).2
        have hP := PowerSavingShell.twice_Y_lt_P X
        exact sr_mixed_inversion_of (sr2WC X p.t) (srf₀ X p.primeSide) (Y X) (P X) n hP (by omega)
  have hCoeff : (∑ n ∈ A, coeff n).re ≤ m A * (-(sr2B p.t * x X / 16)) := by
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
      simpa only [test, sr2Mixed, norm_mul, Complex.norm_conj,
        mul_comm ‖sr2What X p.t (α_k X k)‖ ‖srF₀ X p.primeSide (α_k X k)‖] using
        (neg_le_abs (test k).re).trans (Complex.abs_re_le_norm (test k))

open private avg_le avg_filter_add eventually_L_ge from Goldbach.SieveRangeShell

/-- After the three spectral losses, the usable set has the required unweighted mixed mass. -/
theorem sr2_usable_mass_of (hSigns : sr2_signs) (hMean : sr2_mean) (hPositive : sr2_positive) :
    sr2_usable_mass := by
  intro H p
  let b := sr2B p.t / 96
  have hb : 0 < b := div_pos (buchstab_pos hPositive p) (by norm_num)
  obtain ⟨Xt, hXt, hTestAt⟩ := sr2_mixed_test_of hSigns hMean hPositive H p
  obtain ⟨Xn, _, hNormAt⟩ := sr_global_norms_of sr_signs_of p.primeSide
  obtain ⟨Xw, _, hWeightAt⟩ := sr2_weight_norm_of hSigns p.t (param_range p)
  obtain ⟨Xl, _, hLowAt⟩ := sr_low_arc_of H p.primeSide
  obtain ⟨Xe, _, hEnergyAt⟩ := sr_level_energy_of (srEps p.primeSide) (eps_pos p.primeSide)
  obtain ⟨Xg, _, hLogAt⟩ := eventually_L_ge (8 / b)
  obtain ⟨Xb, _, hBudget⟩ := ps_log_budget_of (128 / b ^ 2) (1 / 100) 12 (by norm_num)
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
    Real.one_le_rpow (one_le_x hX1) (by rw [nu_eq]; norm_num)
  have hF := (hNormAt X (by omega)).1
  have hWhat := hWeightAt X (by omega)
  let test (k : ℕ) := sr2Mixed X p k * (‖gridFourier (Aℤ A) (P X) k‖ / m A)
  have hTest : sr2B p.t * x X / 16 ≤ srAvg X (grid (P X)) test := by
    apply (mul_le_mul_iff_left₀ hm).mp
    calc
      _ = sr2B p.t * x X * m A / 16 := by ring
      _ ≤ _ := hTestAt X (by omega) A hA
      _ = _ := by
        unfold srAvg
        rw [div_mul_eq_mul_div, sum_mul]
        congr 1
        refine sum_congr rfl fun k _ => ?_
        dsimp only [test]
        rw [mul_assoc, div_mul_cancel₀ _ hm.ne']
  have hTest_le (k : ℕ) : test k ≤ sr2Mixed X p k :=
    (mul_le_mul_of_nonneg_left ((div_le_one hm).mpr (target_fourier_le X A k))
      (mixed_nonneg X p k)).trans_eq (mul_one _)
  let outside := (grid (P X)).filter fun k => ¬ srEta X * m A ≤ ‖gridFourier (Aℤ A) (P X) k‖
  let low := (srSpec X A).filter fun k => ¬ srBmin X p.primeSide ≤ B_k X k
  let upper := srUpper X A (srBmin X p.primeSide)
  let small := upper.filter fun k => ¬ 2 * srEnvelope X p.primeSide k < ‖srF₀ X p.primeSide (α_k X k)‖
  have hSpecGrid : srSpec X A ⊆ grid (P X) := filter_subset _ _
  have hUpperGrid : upper ⊆ grid (P X) := (filter_subset _ _).trans hSpecGrid
  have hOutsideGrid : outside ⊆ grid (P X) := filter_subset _ _
  have hOutside : srAvg X outside test ≤ b * x X := by
    have hMixed : srAvg X outside (sr2Mixed X p) ≤ 8 * x X * L X ^ 2 := by
      apply le_of_sq_le_sq _ (by positivity)
      have hFout := (Rows.gridMean_mono (P X) hOutsideGrid (srF₀ X p.primeSide)).trans hF
      exact (mixed_avg_sq_le hOutsideGrid).trans
        ((mul_le_mul hFout hWhat (Rows.gridMean_nonneg _ _ _) (by positivity)).trans_eq (by ring))
    have hlog : 8 / b ≤ L X ^ 3 := (hLogAt X (by omega)).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ (one_le_L hX1) (by decide : 1 ≤ 3))
    calc
      _ ≤ srAvg X outside (fun k => srEta X * sr2Mixed X p k) := by
        refine avg_le fun k hk => ?_
        have hNorm : ‖gridFourier (Aℤ A) (P X) k‖ / m A ≤ srEta X :=
          (div_le_iff₀ hm).mpr (lt_of_not_ge (mem_filter.mp hk).2).le
        exact (mul_le_mul_of_nonneg_left hNorm (mixed_nonneg X p k)).trans_eq (mul_comm _ _)
      _ = srEta X * srAvg X outside (sr2Mixed X p) := by rw [srAvg, srAvg, ← mul_sum, mul_div_assoc]
      _ ≤ srEta X * (8 * x X * L X ^ 2) := mul_le_mul_of_nonneg_left hMixed hη.le
      _ = 8 * x X / L X ^ 3 := by unfold srEta; field_simp [hL.ne']
      _ ≤ _ := by
        apply (div_le_iff₀ (pow_pos hL 3)).mpr
        nlinarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hb).mp hlog) hx.le]
  have hbudget : (128 / b ^ 2) * L X ^ 12 ≤ x X ^ (1 / 100 : ℝ) := by
    simpa only [abs_of_pos (show 0 < 128 / b ^ 2 by positivity)] using hBudget X (by omega)
  have hEnergyBudget : 8 * x X * L X ^ 10 / x X ^ (1 / 100 : ℝ) ≤
      b ^ 2 * x X / (16 * L X ^ 2) := by
    apply (div_le_div_iff₀ (Real.rpow_pos_of_pos hx _) (by positivity)).mpr
    calc
      _ = ((128 / b ^ 2) * L X ^ 12) * (b ^ 2 * x X) := by field_simp [hb.ne']; ring
      _ ≤ x X ^ (1 / 100 : ℝ) * (b ^ 2 * x X) := mul_le_mul_of_nonneg_right hbudget (by positivity)
      _ = _ := mul_comm _ _
  have hLowEnergy : gridMean (P X) low (srF₀ X p.primeSide) ≤ b ^ 2 * x X / (16 * L X ^ 2) :=
    (low_arc_mean_le hX3 hCard hCount (hLowAt X (by omega))).trans
      ((div_le_div_of_nonneg_right (by
          nlinarith only [mul_nonneg hx.le (pow_nonneg hL.le 10)]) (by positivity)).trans hEnergyBudget)
  have hSmallEnergy : gridMean (P X) small (srF₀ X p.primeSide) ≤ b ^ 2 * x X / (16 * L X ^ 2) :=
    (small_envelope_mean_le hX1 hCard (hEnergyAt X (by omega) A hNonempty (targets_support hA)
      _ hBmin)).trans hEnergyBudget
  have hLowLoss : srAvg X low test ≤ b * x X :=
    (avg_le fun k _ => hTest_le k).trans
      (discarded_mixed_le hx hL hb ((filter_subset _ _).trans hSpecGrid) hWhat hLowEnergy)
  have hSmallLoss : srAvg X small test ≤ b * x X :=
    (avg_le fun k _ => hTest_le k).trans
      (discarded_mixed_le hx hL hb ((filter_subset _ _).trans hUpperGrid) hWhat hSmallEnergy)
  have hSplitSpec : srAvg X (srSpec X A) test + srAvg X outside test = srAvg X (grid (P X)) test :=
    avg_filter_add X _ _ (fun k => srEta X * m A ≤ ‖gridFourier (Aℤ A) (P X) k‖)
  have hSplitUpper : srAvg X upper test + srAvg X low test = srAvg X (srSpec X A) test :=
    avg_filter_add X _ _ (fun k => srBmin X p.primeSide ≤ B_k X k)
  have hSplitUsable : srAvg X (srUsable X p.primeSide A) test + srAvg X small test =
      srAvg X upper test :=
    avg_filter_add X _ _ (fun k => 2 * srEnvelope X p.primeSide k < ‖srF₀ X p.primeSide (α_k X k)‖)
  have hUsableBound := avg_le (X := X) (E := srUsable X p.primeSide A) (fun k _ => hTest_le k)
  dsimp only [b] at hOutside hLowLoss hSmallLoss
  linarith only [hTest, hOutside, hLowLoss, hSmallLoss, hSplitSpec, hSplitUpper, hSplitUsable, hUsableBound]

end
end Goldbach
