import Goldbach.EnergySeventhLevels
import Batteries.Tactic.OpenPrivate

/-!
# The mixed test and the usable mass for energy targets

Module G of stage 4 (`SieveRange4Gap`, `SieveRange4GapAuxLevels`) with the cardinality of the
targets replaced by the effective size. The mixed test uses only `A ⊆ sumFailures X`. The three
spectral losses use the spectrum size `1 / (η^(2k) M_k)`, the level energy of the `2k`-th moment
and `x^a ≤ M_k`; the polylogarithmic loss is `L^(10k)` instead of `L^10`.
-/

namespace Goldbach

open Finset
open PowerSavingShell (one_le_x one_le_L)
open SieveRangeShell (grid_pos target_fourier_eq target_fourier_le eps_pos denom_le_level)
open SieveRange4Gap (mixed_nonneg mixed_avg_sq_le discarded_mixed_le low_margin small_margin
  target_margin nu_eq)
open scoped Classical

namespace EnergySeventh

noncomputable section

open private avg_le avg_filter_add eventually_L_ge rpow_ratio_le from Goldbach.SieveRangeShell

/-- The failure gap supplies a signed test against the transform of any set of failures. -/
theorem mixed_test7 {W : SR4Weight} {c : ℝ} (hGap : sr4Gap W c) (H : DirichletLZerosOnLine)
    (p : SRParams4) :
    sr2Eventually fun X => ∀ A : Finset ℕ, A ⊆ sumFailures X → c * x X * m A / 16 ≤
      srAvg X (grid (P X)) (fun j => sr4Mixed W X p j * ‖gridFourier (Aℤ A) (P X) j‖) := by
  obtain ⟨X₁, hX₁, hGapAt⟩ := hGap H p
  refine ⟨X₁, hX₁, ?_⟩
  intro X hX A hA
  have hsub : A ⊆ Icc X (Y X) := hA.trans (filter_subset _ _)
  let coeff (n : ℕ) := addCount (sr4WC W X) (srf₀ X p.primeSide) (Y X) n
  let test (j : ℕ) := sr4What W X (α_k X j) * srF₀ X p.primeSide (α_k X j) *
    (starRingEnd ℂ) (gridFourier (Aℤ A) (P X) j)
  have hFourier : ∑ j ∈ grid (P X), test j = (P X : ℂ) * ∑ n ∈ A, coeff n := by
    calc
      _ = ∑ j ∈ grid (P X), ∑ n ∈ A, sr4What W X (α_k X j) * srF₀ X p.primeSide (α_k X j) *
          e (-(n : ℝ) * α_k X j) := by
        refine sum_congr rfl fun j _ => ?_
        simp only [test, target_fourier_eq, srAhat, map_sum, Fourier.conj_e, neg_mul, mul_sum]
      _ = ∑ n ∈ A, ∑ j ∈ grid (P X), sr4What W X (α_k X j) * srF₀ X p.primeSide (α_k X j) *
          e (-(n : ℝ) * α_k X j) := sum_comm
      _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun n hn => ?_
        have hnY := (mem_Icc.mp (hsub hn)).2
        have hP := PowerSavingShell.twice_Y_lt_P X
        exact sr_mixed_inversion_of (sr4WC W X) (srf₀ X p.primeSide) (Y X) (P X) n hP (by omega)
  have hCoeff : (∑ n ∈ A, coeff n).re ≤ m A * (-(c * x X / 16)) := by
    rw [Complex.re_sum]
    exact (sum_le_sum (fun n hn => hGapAt X hX n (hA hn))).trans_eq
      (by simp [m, nsmul_eq_mul])
  unfold srAvg
  apply (le_div_iff₀ (grid_pos X)).mpr
  calc
    _ ≤ -(∑ j ∈ grid (P X), test j).re := by
      rw [hFourier, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
      nlinarith only [mul_le_mul_of_nonneg_left hCoeff (grid_pos X).le]
    _ = ∑ j ∈ grid (P X), -(test j).re := by rw [Complex.re_sum, sum_neg_distrib]
    _ ≤ _ := by
      refine sum_le_sum fun j _ => ?_
      simpa only [test, sr4Mixed, norm_mul, Complex.norm_conj,
        mul_comm ‖sr4What W X (α_k X j)‖ ‖srF₀ X p.primeSide (α_k X j)‖] using
        (neg_le_abs (test j).re).trans (Complex.abs_re_le_norm (test j))

/-- Prime-side square mass on the low arcs of the spectrum, with any effective size `M`. -/
lemma low_arc_mean_le7 {X k : ℕ} {ps : SRParams} {a M : ℝ} {A : Finset ℕ} (hX : 3 ≤ X)
    (hexp : 2 * srEps ps + srNu ps / 2 + 1 / 100 ≤ a)
    (hCard : x X ^ a ≤ M)
    (hCount : ((srSpec X A).card : ℝ) / P X ≤ 1 / (srEta X ^ (2 * k) * M))
    (hLow : ∀ (α : ℝ) (d : ArcData), Arc (Q X) α d → d.q ≤ srR₀ X ps →
      ‖srF₀ X ps α‖ ≤ x X ^ srEps ps * Real.sqrt (x X * B X d)) :
    gridMean (P X) ((srSpec X A).filter fun j => ¬ srBmin X ps ≤ B_k X j) (srF₀ X ps) ≤
      x X * L X ^ (10 * k) / x X ^ (1 / 100 : ℝ) := by
  have hX1 : 1 ≤ X := by omega
  have hx1 := one_le_x hX1
  have hx := zero_lt_one.trans_le hx1
  have hL : 0 < L X := zero_lt_one.trans_le (one_le_L hX1)
  have hM : 0 < M := (Real.rpow_pos_of_pos hx _).trans_le hCard
  let low := (srSpec X A).filter fun j => ¬ srBmin X ps ≤ B_k X j
  have hν : srNu ps / 2 ≤ srNu ps := by linarith only [SieveRangeGap.nu_pos ps]
  have hPoint : ∀ j ∈ low, ‖srF₀ X ps (α_k X j)‖ ^ 2 ≤
      x X * x X ^ (2 * srEps ps + srNu ps / 2) := by
    intro j hj
    let d := (chosenArc X j).val
    have hd : Arc (Q X) (α_k X j) d := (chosenArc X j).property hX
    have hB : B X d ≤ srBmin X ps := (lt_of_not_ge (mem_filter.mp hj).2).le
    have hq : d.q ≤ srR₀ X ps := by
      apply (Nat.le_floor_iff (Real.rpow_nonneg hx.le _)).mpr
      exact (denom_le_level X d).trans (hB.trans (Real.rpow_le_rpow_of_exponent_le hx1 hν))
    calc
      _ ≤ (x X ^ srEps ps * Real.sqrt (x X * srBmin X ps)) ^ 2 := by
        apply pow_le_pow_left₀ (norm_nonneg _)
        exact (hLow _ d hd hq).trans (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hB hx.le)) (Real.rpow_nonneg hx.le _))
      _ = _ := by
        rw [mul_pow, Real.sq_sqrt (by unfold srBmin; positivity), srBmin,
          ← Real.rpow_mul_natCast hx.le, Real.rpow_add hx]
        push_cast
        ring_nf
  have hLowCard : (low.card : ℝ) / P X ≤ 1 / (srEta X ^ (2 * k) * M) :=
    (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) (grid_pos X).le).trans hCount
  have hRatio : x X ^ (2 * srEps ps + srNu ps / 2) / M ≤ 1 / x X ^ (1 / 100 : ℝ) :=
    rpow_ratio_le hX1 hexp hCard
  calc
    _ ≤ (low.card : ℝ) / P X * (x X * x X ^ (2 * srEps ps + srNu ps / 2)) :=
      GeneralTargets.gridMean_le_card_mul hPoint
    _ ≤ (1 / (srEta X ^ (2 * k) * M)) * (x X * x X ^ (2 * srEps ps + srNu ps / 2)) :=
      mul_le_mul_of_nonneg_right hLowCard (by positivity)
    _ = (x X * L X ^ (10 * k)) * (x X ^ (2 * srEps ps + srNu ps / 2) / M) := by
      rw [← one_div_mul_one_div, eta_pow_inv]
      ring
    _ ≤ (x X * L X ^ (10 * k)) * (1 / x X ^ (1 / 100 : ℝ)) :=
      mul_le_mul_of_nonneg_left hRatio (by positivity)
    _ = _ := mul_one_div _ _

/-- Prime-side square mass where the envelope is not exceeded, with any effective size `M`. -/
lemma small_envelope_mean_le7 {X k : ℕ} {ps : SRParams} {a M : ℝ} {A : Finset ℕ} (hX : 1 ≤ X)
    (hB : 3 * srEps ps + 1 / 100 ≤ srNu ps / 2) (ha : 3 * srEps ps + 1 / 100 ≤ a)
    (hCard : x X ^ a ≤ M)
    (hEnergy : srAvg X (srUpper X A (srBmin X ps)) (fun j => (x X / B_k X j) ^ 2) ≤
      x X ^ (1 + srEps ps) / srEta X ^ (2 * k) * (1 / srBmin X ps + 1 / M)) :
    gridMean (P X) ((srUpper X A (srBmin X ps)).filter
      fun j => ¬ 2 * srEnvelope X ps j < ‖srF₀ X ps (α_k X j)‖) (srF₀ X ps) ≤
      8 * x X * L X ^ (10 * k) / x X ^ (1 / 100 : ℝ) := by
  have hx := zero_lt_one.trans_le (one_le_x hX)
  have hL : 0 < L X := zero_lt_one.trans_le (one_le_L hX)
  have hBmin : 0 < srBmin X ps := Real.rpow_pos_of_pos hx _
  have hM := (Real.rpow_pos_of_pos hx _).trans_le hCard
  let small := (srUpper X A (srBmin X ps)).filter
    fun j => ¬ 2 * srEnvelope X ps j < ‖srF₀ X ps (α_k X j)‖
  let scale := 4 * (x X ^ srEps ps) ^ 2
  have hPoint : ∀ j ∈ small, ‖srF₀ X ps (α_k X j)‖ ^ 2 ≤ scale * (x X / B_k X j) ^ 2 := by
    intro j hj
    have h := pow_le_pow_left₀ (norm_nonneg _)
      (le_of_not_gt (mem_filter.mp hj).2) 2
    exact h.trans_eq (by unfold srEnvelope scale; ring)
  have hSw : x X ^ (3 * srEps ps) / srBmin X ps ≤ 1 / x X ^ (1 / 100 : ℝ) :=
    rpow_ratio_le hX (v := srNu ps / 2) hB (le_refl _)
  have hAw : x X ^ (3 * srEps ps) / M ≤ 1 / x X ^ (1 / 100 : ℝ) :=
    rpow_ratio_le hX ha hCard
  have hscale : scale * x X ^ (1 + srEps ps) = 4 * x X * x X ^ (3 * srEps ps) := by
    dsimp only [scale]
    rw [← Real.rpow_mul_natCast hx.le, Real.rpow_add hx 1, Real.rpow_one]
    push_cast
    rw [show 4 * x X ^ (srEps ps * 2) * (x X * x X ^ srEps ps) =
      4 * x X * (x X ^ (srEps ps * 2) * x X ^ srEps ps) by ring,
      ← Real.rpow_add hx, show srEps ps * 2 + srEps ps = 3 * srEps ps by ring]
  calc
    _ ≤ srAvg X small (fun j => scale * (x X / B_k X j) ^ 2) := avg_le hPoint
    _ ≤ scale * srAvg X (srUpper X A (srBmin X ps)) (fun j => (x X / B_k X j) ^ 2) := by
      unfold srAvg
      rw [← mul_div_assoc, mul_sum]
      exact div_le_div_of_nonneg_right
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity))
        (grid_pos X).le
    _ ≤ scale * (x X ^ (1 + srEps ps) / srEta X ^ (2 * k) * (1 / srBmin X ps + 1 / M)) :=
      mul_le_mul_of_nonneg_left hEnergy (by dsimp only [scale]; positivity)
    _ = (scale * x X ^ (1 + srEps ps)) * L X ^ (10 * k) * (1 / srBmin X ps + 1 / M) := by
      rw [div_eta_pow]
      ring
    _ = (4 * x X * L X ^ (10 * k)) *
        (x X ^ (3 * srEps ps) / srBmin X ps + x X ^ (3 * srEps ps) / M) := by
      rw [hscale]
      ring
    _ ≤ (4 * x X * L X ^ (10 * k)) * (1 / x X ^ (1 / 100 : ℝ) + 1 / x X ^ (1 / 100 : ℝ)) :=
      mul_le_mul_of_nonneg_left (add_le_add hSw hAw) (by positivity)
    _ = _ := by ring

/-- After the three spectral losses, the usable set keeps the mixed mass `c x / 32`. -/
theorem usable_mass7 {W : SR4Weight} {c : ℝ} (hc : 0 < c) (hNorm : sr4Norm W)
    (hGap : sr4Gap W c) (k : ℕ) (hk : 1 ≤ k) : Usable7 W c k := by
  intro H p
  let b := c / 96
  have hb : 0 < b := div_pos hc (by norm_num)
  obtain ⟨Xt, hXt, hTestAt⟩ := mixed_test7 hGap H p
  obtain ⟨Xn, _, hNormAt⟩ := sr_global_norms_of sr_signs_of p.primeSide
  obtain ⟨Xw, _, hWeightAt⟩ := hNorm
  obtain ⟨Xl, _, hLowAt⟩ := sr_low_arc_of H p.primeSide
  obtain ⟨Xe, _, hEnergyAt⟩ := level_energy7 (srEps p.primeSide) (eps_pos p.primeSide) k hk
  obtain ⟨Xg, _, hLogAt⟩ := eventually_L_ge (28000 / b)
  obtain ⟨Xb, _, hBudget⟩ :=
    ps_log_budget_of (8 * 14000 ^ 2 / b ^ 2) (1 / 100) (10 * k + 2) (by norm_num)
  let X₁ := max Xt (max Xn (max Xw (max Xl (max Xe (max Xg Xb)))))
  refine ⟨X₁, hXt.trans (le_max_left _ _), fun X hX A hA => ?_⟩
  dsimp only [X₁] at hX
  have hX3 : 3 ≤ X := by omega
  have hX1 : 1 ≤ X := by omega
  obtain ⟨hkX, hEnergyX⟩ := hEnergyAt X (by omega)
  have hx := zero_lt_one.trans_le (one_le_x hX1)
  have hL : 0 < L X := zero_lt_one.trans_le (one_le_L hX1)
  have hη : 0 < srEta X := by unfold srEta; positivity
  have hCard : x X ^ p.a ≤ effSize k A := targets_effSize hA
  have hNonempty : A.Nonempty := hA.2.1
  have hm := m_pos hNonempty
  have hsub := targets_subset hA
  have hCount := spectrum_size7 hX3 hkX hNonempty hsub
  have hBmin : 1 ≤ srBmin X p.primeSide :=
    Real.one_le_rpow (one_le_x hX1) (by rw [nu_eq p]; norm_num)
  have hF := (hNormAt X (by omega)).1
  have hWhat := hWeightAt X (by omega)
  let test (j : ℕ) := sr4Mixed W X p j * (‖gridFourier (Aℤ A) (P X) j‖ / m A)
  have hTest : c * x X / 16 ≤ srAvg X (grid (P X)) test := by
    apply (mul_le_mul_iff_left₀ hm).mp
    calc
      _ = c * x X * m A / 16 := by ring
      _ ≤ _ := hTestAt X (by omega) A hA.1
      _ = _ := by
        unfold srAvg
        rw [div_mul_eq_mul_div, sum_mul]
        congr 1
        refine sum_congr rfl fun j _ => ?_
        dsimp only [test]
        rw [mul_assoc, div_mul_cancel₀ _ hm.ne']
  have hTest_le (j : ℕ) : test j ≤ sr4Mixed W X p j :=
    (mul_le_mul_of_nonneg_left ((div_le_one hm).mpr (target_fourier_le X A j))
      (mixed_nonneg W X p j)).trans_eq (mul_one _)
  let outside := (grid (P X)).filter fun j => ¬ srEta X * m A ≤ ‖gridFourier (Aℤ A) (P X) j‖
  let low := (srSpec X A).filter fun j => ¬ srBmin X p.primeSide ≤ B_k X j
  let upper := srUpper X A (srBmin X p.primeSide)
  let small := upper.filter fun j =>
    ¬ 2 * srEnvelope X p.primeSide j < ‖srF₀ X p.primeSide (α_k X j)‖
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
      _ ≤ srAvg X outside (fun j => srEta X * sr4Mixed W X p j) := by
        refine avg_le fun j hj => ?_
        have hNorm : ‖gridFourier (Aℤ A) (P X) j‖ / m A ≤ srEta X :=
          (div_le_iff₀ hm).mpr (lt_of_not_ge (mem_filter.mp hj).2).le
        exact (mul_le_mul_of_nonneg_left hNorm (mixed_nonneg W X p j)).trans_eq (mul_comm _ _)
      _ = srEta X * srAvg X outside (sr4Mixed W X p) := by
        rw [srAvg, srAvg, ← mul_sum, mul_div_assoc]
      _ ≤ srEta X * (28000 * x X * L X ^ 2) := mul_le_mul_of_nonneg_left hMixed hη.le
      _ = 28000 * x X / L X ^ 3 := by unfold srEta; field_simp [hL.ne']
      _ ≤ _ := by
        apply (div_le_iff₀ (pow_pos hL 3)).mpr
        nlinarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hb).mp hlog) hx.le]
  have hbudget : (8 * 14000 ^ 2 / b ^ 2) * L X ^ (10 * k + 2) ≤ x X ^ (1 / 100 : ℝ) := by
    simpa only [abs_of_pos (show 0 < 8 * 14000 ^ 2 / b ^ 2 by positivity)] using
      hBudget X (by omega)
  have hEnergyBudget : 8 * x X * L X ^ (10 * k) / x X ^ (1 / 100 : ℝ) ≤
      b ^ 2 * x X / (14000 ^ 2 * L X ^ 2) := by
    apply (div_le_div_iff₀ (Real.rpow_pos_of_pos hx _) (by positivity)).mpr
    calc
      _ = ((8 * 14000 ^ 2 / b ^ 2) * L X ^ (10 * k + 2)) * (b ^ 2 * x X) := by
        rw [show L X ^ (10 * k + 2) = L X ^ (10 * k) * L X ^ 2 from pow_add _ _ _]
        field_simp [hb.ne']
      _ ≤ x X ^ (1 / 100 : ℝ) * (b ^ 2 * x X) :=
        mul_le_mul_of_nonneg_right hbudget (by positivity)
      _ = _ := mul_comm _ _
  have hLowEnergy : gridMean (P X) low (srF₀ X p.primeSide) ≤
      b ^ 2 * x X / (14000 ^ 2 * L X ^ 2) :=
    (low_arc_mean_le7 hX3 (low_margin p) hCard hCount (hLowAt X (by omega))).trans
      ((div_le_div_of_nonneg_right (by
          nlinarith only [mul_nonneg hx.le (pow_nonneg hL.le (10 * k))]) (by positivity)).trans
        hEnergyBudget)
  have hSmallEnergy : gridMean (P X) small (srF₀ X p.primeSide) ≤
      b ^ 2 * x X / (14000 ^ 2 * L X ^ 2) :=
    (small_envelope_mean_le7 hX1 (small_margin p) (target_margin p) hCard
      (hEnergyX A hNonempty hsub _ hBmin)).trans hEnergyBudget
  have hLowLoss : srAvg X low test ≤ b * x X :=
    (avg_le fun j _ => hTest_le j).trans
      (discarded_mixed_le hx hL hb ((filter_subset _ _).trans hSpecGrid) hWhat hLowEnergy)
  have hSmallLoss : srAvg X small test ≤ b * x X :=
    (avg_le fun j _ => hTest_le j).trans
      (discarded_mixed_le hx hL hb ((filter_subset _ _).trans hUpperGrid) hWhat hSmallEnergy)
  have hSplitSpec : srAvg X (srSpec X A) test + srAvg X outside test =
      srAvg X (grid (P X)) test :=
    avg_filter_add X _ _ (fun j => srEta X * m A ≤ ‖gridFourier (Aℤ A) (P X) j‖)
  have hSplitUpper : srAvg X upper test + srAvg X low test = srAvg X (srSpec X A) test :=
    avg_filter_add X _ _ (fun j => srBmin X p.primeSide ≤ B_k X j)
  have hSplitUsable : srAvg X (srUsable X p.primeSide A) test + srAvg X small test =
      srAvg X upper test :=
    avg_filter_add X _ _
      (fun j => 2 * srEnvelope X p.primeSide j < ‖srF₀ X p.primeSide (α_k X j)‖)
  have hUsableBound := avg_le (X := X) (E := srUsable X p.primeSide A) (fun j _ => hTest_le j)
  dsimp only [b] at hOutside hLowLoss hSmallLoss
  linarith only [hTest, hOutside, hLowLoss, hSmallLoss, hSplitSpec, hSplitUpper, hSplitUsable,
    hUsableBound]

end
end EnergySeventh
end Goldbach
