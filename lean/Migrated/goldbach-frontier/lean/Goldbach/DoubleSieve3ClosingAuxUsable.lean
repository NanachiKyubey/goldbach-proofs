import Goldbach.DoubleSieve3ClosingAuxMass
import Goldbach.DoubleSieveClosingAuxUsable

/-! Module F2 of the double sieve at `17/131`: the usable spectrum of an arbitrary whole factor keeps
half of the mixed mass (the file `DoubleSieveClosingAuxUsable` with `DS3Params`, `ds3Targets`; the
three discarded parts are bounded by (N) the global norms, (L) the low-arc hypothesis `ds3WholeLow`
and the grid energy above `B_min` with the envelope `x^e x/B`, `e ≤ 2ε`). The factor-independent
helpers (`avg_le'`, `small_mean_le`, ...) are imported from `DoubleSieveClosingAuxUsable`. -/

namespace Goldbach

open Finset DoubleSieve3Closing
open DoubleSieveClosing (usable_subset_grid eventually_L_ge avg_le' avg_filter_add' mixed_nonneg'
  mixed_avg_sq_le' discarded_mixed_le' small_mean_le)
open SieveRangeClosing (x_pos one_le_x L_pos eps_pos)
open SieveRangeShell (grid_pos target_fourier_le)
open scoped Classical

noncomputable section

namespace DoubleSieve3Closing

/-- After the three spectral losses the usable set of the factor keeps the mixed mass `c x/2`. -/
theorem ds3_usable_mass (W : DSWeight) (p : DS3Params) (Fp : ℕ → ℝ → ℂ) (e c CF CW : ℝ)
    (hc : 0 < c) (hCF : 0 < CF) (hCW : 0 < CW) (he : e ≤ 2 * srEps p.primeSide)
    (hFn : sr2Eventually fun X => gridMean (P X) (grid (P X)) (Fp X) ≤ CF * x X * L X ^ 2)
    (hWn : sr2Eventually fun X => gridMean (P X) (grid (P X)) (dsWhat W X) ≤ CW * x X * L X ^ 2)
    (hLow : sr2Eventually fun X => ∀ A : Finset ℕ, ds3Targets X p A →
      gridMean (P X) ((srSpec X A).filter fun k => ¬ srBmin X p.primeSide ≤ B_k X k) (Fp X) ≤
        x X ^ (1 - (1 / 200 : ℝ))) :
    sr2Eventually fun X => ∀ A : Finset ℕ, ds3Targets X p A →
      c * x X * m A ≤ srAvg X (grid (P X))
        (fun k => dsMixed (Fp X) W X k * ‖gridFourier (Aℤ A) (P X) k‖) →
      c * x X / 2 ≤ srAvg X (dsUsable (Fp X) X p.primeSide e A) (dsMixed (Fp X) W X) := by
  let p₀ := p.primeSide
  let b := c / 8
  have hb : 0 < b := div_pos hc (by norm_num)
  obtain ⟨Xn, hXn, hNormAt⟩ := hFn
  obtain ⟨Xw, _, hWeightAt⟩ := hWn
  obtain ⟨Xl, _, hLowAt⟩ := hLow
  obtain ⟨Xe, _, hEnergyAt⟩ := sr_level_energy_of (srEps p₀) (eps_pos p₀)
  obtain ⟨Xg, _, hLogAt⟩ := eventually_L_ge ((CF + CW) / b)
  obtain ⟨Xb, _, hBudget⟩ := ps_log_budget_of (8 * CW / b ^ 2) (1 / 100) 12 (by norm_num)
  obtain ⟨Xc, _, hBudgetLow⟩ := ps_log_budget_of (CW / b ^ 2) (1 / 200) 2 (by norm_num)
  let X₁ := max Xn (max Xw (max Xl (max Xe (max Xg (max Xb Xc)))))
  refine ⟨X₁, hXn.trans (le_max_left _ _), fun X hX A hA hTestAt => ?_⟩
  dsimp only [X₁] at hX
  simp only [max_le_iff] at hX
  obtain ⟨hxn, hxw, hxl, hxe, hxg, hxb, hxc⟩ := hX
  have hX3 : 3 ≤ X := hXn.trans hxn
  have hx := x_pos hX3
  have hL := L_pos X
  have hL1 : 1 ≤ L X := PowerSavingShell.one_le_L (by omega)
  have hη : 0 < srEta X := by unfold srEta; positivity
  have hCard : x X ^ p.a ≤ m A := target_card_lower hA
  have hm := target_card_pos hX3 hA
  have hNonempty : A.Nonempty := card_pos.mp (Nat.cast_pos.mp hm)
  have hBmin : 1 ≤ srBmin X p₀ :=
    Real.one_le_rpow (one_le_x hX3) (by rw [nu_eq p]; norm_num)
  have hF := hNormAt X hxn
  have hWhat := hWeightAt X hxw
  let mixed := dsMixed (Fp X) W X
  let test (k : ℕ) := mixed k * (‖gridFourier (Aℤ A) (P X) k‖ / m A)
  have hTest : c * x X ≤ srAvg X (grid (P X)) test := by
    apply (mul_le_mul_iff_left₀ hm).mp
    calc
      _ = c * x X * m A := by ring
      _ ≤ _ := hTestAt
      _ = _ := by
        unfold srAvg
        rw [div_mul_eq_mul_div, sum_mul]
        congr 1
        refine sum_congr rfl fun k _ => ?_
        dsimp only [test, mixed]
        rw [mul_assoc, div_mul_cancel₀ _ hm.ne']
  have hTest_le (k : ℕ) : test k ≤ mixed k :=
    (mul_le_mul_of_nonneg_left ((div_le_one hm).mpr (target_fourier_le X A k))
      (mixed_nonneg' _ W X k)).trans_eq (mul_one _)
  let outside := (grid (P X)).filter fun k => ¬ srEta X * m A ≤ ‖gridFourier (Aℤ A) (P X) k‖
  let low := (srSpec X A).filter fun k => ¬ srBmin X p₀ ≤ B_k X k
  let upper := srUpper X A (srBmin X p₀)
  let small := upper.filter fun k =>
    ¬ 2 * (x X ^ e * (x X / B_k X k)) < ‖Fp X (α_k X k)‖
  have hSpecGrid : srSpec X A ⊆ grid (P X) := filter_subset _ _
  have hUpperGrid : upper ⊆ grid (P X) := (filter_subset _ _).trans hSpecGrid
  have hOutsideGrid : outside ⊆ grid (P X) := filter_subset _ _
  have hOutside : srAvg X outside test ≤ b * x X := by
    have hMixed : srAvg X outside mixed ≤ (CF + CW) * x X * L X ^ 2 := by
      apply le_of_sq_le_sq _ (by positivity)
      have hFout := (Rows.gridMean_mono (P X) hOutsideGrid (Fp X)).trans hF
      refine (mixed_avg_sq_le' hOutsideGrid).trans
        ((mul_le_mul hFout hWhat (Rows.gridMean_nonneg _ _ _) (by positivity)).trans ?_)
      have hprod : CF * CW ≤ (CF + CW) ^ 2 := by nlinarith only [hCF, hCW]
      calc
        CF * x X * L X ^ 2 * (CW * x X * L X ^ 2) = (CF * CW) * (x X * L X ^ 2) ^ 2 := by ring
        _ ≤ (CF + CW) ^ 2 * (x X * L X ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_right hprod (sq_nonneg _)
        _ = _ := by ring
    have hlog : (CF + CW) / b ≤ L X ^ 3 := (hLogAt X hxg).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ hL1 (by decide : 1 ≤ 3))
    calc
      _ ≤ srAvg X outside (fun k => srEta X * mixed k) := by
        refine avg_le' fun k hk => ?_
        have hNorm : ‖gridFourier (Aℤ A) (P X) k‖ / m A ≤ srEta X :=
          (div_le_iff₀ hm).mpr (lt_of_not_ge (mem_filter.mp hk).2).le
        exact (mul_le_mul_of_nonneg_left hNorm (mixed_nonneg' _ W X k)).trans_eq (mul_comm _ _)
      _ = srEta X * srAvg X outside mixed := by
        rw [srAvg, srAvg, ← mul_sum, mul_div_assoc]
      _ ≤ srEta X * ((CF + CW) * x X * L X ^ 2) := mul_le_mul_of_nonneg_left hMixed hη.le
      _ = (CF + CW) * x X / L X ^ 3 := by unfold srEta; field_simp [hL.ne']
      _ ≤ _ := by
        apply (div_le_iff₀ (pow_pos hL 3)).mpr
        nlinarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hb).mp hlog) hx.le]
  have hbudget : (8 * CW / b ^ 2) * L X ^ 12 ≤ x X ^ (1 / 100 : ℝ) := by
    simpa only [abs_of_pos (show 0 < 8 * CW / b ^ 2 by positivity)] using hBudget X hxb
  have hEnergyBudget : 8 * x X * L X ^ 10 / x X ^ (1 / 100 : ℝ) ≤
      b ^ 2 * x X / (CW * L X ^ 2) := by
    apply (div_le_div_iff₀ (Real.rpow_pos_of_pos hx _) (by positivity)).mpr
    calc
      _ = ((8 * CW / b ^ 2) * L X ^ 12) * (b ^ 2 * x X) := by
        field_simp [hb.ne']
      _ ≤ x X ^ (1 / 100 : ℝ) * (b ^ 2 * x X) :=
        mul_le_mul_of_nonneg_right hbudget (by positivity)
      _ = _ := mul_comm _ _
  have hLowEnergy : gridMean (P X) low (Fp X) ≤ b ^ 2 * x X / (CW * L X ^ 2) := by
    have hbl : (CW / b ^ 2) * L X ^ 2 ≤ x X ^ (1 / 200 : ℝ) := by
      simpa only [abs_of_pos (show 0 < CW / b ^ 2 by positivity)] using hBudgetLow X hxc
    refine (hLowAt X hxl A hA).trans ?_
    rw [le_div_iff₀ (by positivity)]
    calc
      x X ^ (1 - (1 / 200 : ℝ)) * (CW * L X ^ 2) =
          b ^ 2 * (x X ^ (1 - (1 / 200 : ℝ)) * ((CW / b ^ 2) * L X ^ 2)) := by
        field_simp [hb.ne']
      _ ≤ b ^ 2 * (x X ^ (1 - (1 / 200 : ℝ)) * x X ^ (1 / 200 : ℝ)) := by gcongr
      _ = _ := by
        rw [← Real.rpow_add hx, show 1 - (1 / 200 : ℝ) + 1 / 200 = 1 by ring, Real.rpow_one]
  have hε := eps_le p
  have hSmallEnergy : gridMean (P X) small (Fp X) ≤ b ^ 2 * x X / (CW * L X ^ 2) :=
    (small_mean_le (Fp X) hX3 he (by rw [nu_eq p]; linarith only [hε])
      (by linarith only [hε, a_gt p]) hCard
      (hEnergyAt X hxe A hNonempty (targets_subset hA) _ hBmin)).trans hEnergyBudget
  have hLowLoss : srAvg X low test ≤ b * x X :=
    (avg_le' fun k _ => hTest_le k).trans
      (discarded_mixed_le' hx hL hb hCW ((filter_subset _ _).trans hSpecGrid) hWhat hLowEnergy)
  have hSmallLoss : srAvg X small test ≤ b * x X :=
    (avg_le' fun k _ => hTest_le k).trans
      (discarded_mixed_le' hx hL hb hCW ((filter_subset _ _).trans hUpperGrid) hWhat
        hSmallEnergy)
  have hSplitSpec : srAvg X (srSpec X A) test + srAvg X outside test =
      srAvg X (grid (P X)) test :=
    avg_filter_add' X _ _ (fun k => srEta X * m A ≤ ‖gridFourier (Aℤ A) (P X) k‖)
  have hSplitUpper : srAvg X upper test + srAvg X low test = srAvg X (srSpec X A) test :=
    avg_filter_add' X _ _ (fun k => srBmin X p₀ ≤ B_k X k)
  have hSplitUsable : srAvg X (dsUsable (Fp X) X p₀ e A) test + srAvg X small test =
      srAvg X upper test :=
    avg_filter_add' X _ _ (fun k => 2 * (x X ^ e * (x X / B_k X k)) < ‖Fp X (α_k X k)‖)
  have hUsableBound := avg_le' (X := X) (E := dsUsable (Fp X) X p₀ e A) (fun k _ => hTest_le k)
  dsimp only [b] at hOutside hLowLoss hSmallLoss
  change _ ≤ srAvg X (dsUsable (Fp X) X p₀ e A) mixed
  have hcx : 0 < c * x X := mul_pos hc hx
  linarith only [hTest, hOutside, hLowLoss, hSmallLoss, hSplitSpec, hSplitUpper, hSplitUsable,
    hUsableBound, hcx]

end DoubleSieve3Closing

end
end Goldbach
