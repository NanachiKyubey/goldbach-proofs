import Goldbach.SieveRange2BuchstabAuxApprox

namespace Goldbach.SieveRange2Buchstab

open Finset MeasureTheory
open scoped Interval

noncomputable section

private lemma criticalU_eq : (criticalU : ℝ) = 1 / sr2T₀ := by
  norm_num [criticalU, sr2T₀]

lemma omega_enclosure :
    56145873041977769 / (10 : ℝ)^17 ≤ sr2Omega (1 / sr2T₀) ∧
    sr2Omega (1 / sr2T₀) ≤ 56145873041977770 / (10 : ℝ)^17 := by
  have hs : (criticalOffset : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by exact_mod_cast criticalOffset_checked.1, by exact_mod_cast criticalOffset_checked.2⟩
  have hx : cellPoint 35 (criticalOffset : ℝ) = (criticalU : ℝ) := by
    simp only [cellPoint, criticalOffset, Rat.cast_mul, Rat.cast_sub, Rat.cast_ofNat]
    ring
  have h := layer_approx 35 (by decide) hs
  have hError : |sr2Omega (criticalU : ℝ) - (omegaValue : ℝ)| ≤ 1 / (10 : ℝ)^19 := by
    rw [hx, layerPolynomial, ← cast_polyEval] at h
    exact h.trans (by norm_num [residualBudget])
  have hlo : 561458730419777691 / (10 : ℝ)^18 ≤ (omegaValue : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr omega_value_checked.1
  have hhi : (omegaValue : ℝ) ≤ 561458730419777699 / (10 : ℝ)^18 := by
    simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr omega_value_checked.2
  rw [← criticalU_eq]
  exact ⟨by linarith only [hlo, (abs_le.mp hError).1], by linarith only [hhi, (abs_le.mp hError).2]⟩

private def markIntegrand (w : ℝ) : ℝ := sr2Omega w / ((criticalU : ℝ) - w)

private def markPolynomial (i : ℕ) : ℝ → ℝ := polyEval coefficientCount (fun k => (markRow i k : ℝ))

private lemma mark_residual {i : ℕ} (hi : i < 15) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    |((criticalU : ℝ) - cellPoint (13 + i) s) * markPolynomial i s - layerPolynomial (13 + i) s| ≤
      (residualBudget : ℝ) := by
  have h := rational_residual (mark_checked ⟨i, hi⟩) hs
  have hD : ((criticalU - gridPoint (13 + i) : ℚ) : ℝ) + ((-(1 / 8) : ℚ) : ℝ) * s =
      (criticalU : ℝ) - cellPoint (13 + i) s := by
    simp only [Rat.cast_sub, Rat.cast_neg, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, cellPoint]
    ring
  have hRhs : polyEval (coefficientCount + 1) (fun k => (markRhs i k : ℝ)) s =
      layerPolynomial (13 + i) s := by
    simp only [polyEval, layerPolynomial]
    rw [Finset.sum_range_succ (fun k => (markRhs i k : ℝ) * s ^ k) coefficientCount]
    simp only [markRhs, lt_irrefl, if_false, Rat.cast_zero, zero_mul, add_zero]
    exact sum_congr rfl fun k hk => by rw [if_pos (mem_range.mp hk)]
  rw [hD, hRhs] at h
  exact h

private lemma mark_approx {i : ℕ} (hi : i < 15) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hw : 1 ≤ (criticalU : ℝ) - cellPoint (13 + i) s) :
    |markIntegrand (cellPoint (13 + i) s) - markPolynomial i s| ≤ 41 * (residualBudget : ℝ) := by
  let w := cellPoint (13 + i) s
  let d : ℝ := (criticalU : ℝ) - w
  have hd : 0 < d := zero_lt_one.trans_le hw
  have hε : 0 ≤ (residualBudget : ℝ) := by norm_num [residualBudget]
  have hLayer := layer_approx (13 + i) (by omega) hs
  have hLayer' : |sr2Omega w - layerPolynomial (13 + i) s| ≤ 40 * (residualBudget : ℝ) := by
    refine hLayer.trans (mul_le_mul_of_nonneg_right ?_ hε)
    exact_mod_cast (show 13 + i + 1 ≤ 40 by omega)
  have hRes : |layerPolynomial (13 + i) s - d * markPolynomial i s| ≤ (residualBudget : ℝ) := by
    rw [abs_sub_comm]
    exact mark_residual hi hs
  have hEq : d * markIntegrand w = sr2Omega w := by
    change d * (sr2Omega w / d) = sr2Omega w
    exact mul_div_cancel₀ _ hd.ne'
  apply remove_positive_scale hd
  rw [hEq]
  calc
    _ ≤ |sr2Omega w - layerPolynomial (13 + i) s| + |layerPolynomial (13 + i) s - d * markPolynomial i s| :=
      abs_sub_le _ _ _
    _ ≤ 40 * (residualBudget : ℝ) + (residualBudget : ℝ) := add_le_add hLayer' hRes
    _ = 41 * (residualBudget : ℝ) := by ring
    _ ≤ _ := le_mul_of_one_le_left (by positivity) hw

private lemma mark_continuous : ContinuousOn markIntegrand (Set.Icc ((criticalU : ℝ) / 2) ((criticalU : ℝ) - 1)) := by
  have hU : 4 ≤ (criticalU : ℝ) ∧ (criticalU : ℝ) ≤ 6 := by norm_num [criticalU]
  refine (omega_continuousOn.mono ?_).div (continuous_const.sub continuous_id).continuousOn ?_
  · exact fun w hw => ⟨by linarith [hU.1, hw.1], by linarith [hU.2, hw.2]⟩
  · intro w hw
    change (criticalU : ℝ) - w ≠ 0
    linarith [hw.2]

private lemma mark_cell_domain {i : ℕ} (hi : i < 15) :
    0 ≤ (markLeft i : ℝ) ∧ (markLeft i : ℝ) ≤ (markRight i : ℝ) ∧ (markRight i : ℝ) ≤ 1 ∧
      (criticalU : ℝ) / 2 ≤ (markCut i : ℝ) ∧ (markCut (i + 1) : ℝ) ≤ (criticalU : ℝ) - 1 := by
  obtain ⟨ha, hab, hb, hlo, hhi⟩ := mark_domain_checked ⟨i, hi⟩
  exact ⟨by exact_mod_cast ha, by exact_mod_cast hab, by exact_mod_cast hb,
    by exact_mod_cast hlo, by exact_mod_cast hhi⟩

private lemma mark_cell_ends (i : ℕ) :
    cellPoint (13 + i) (markLeft i : ℝ) = (markCut i : ℝ) ∧
    cellPoint (13 + i) (markRight i : ℝ) = (markCut (i + 1) : ℝ) := by
  constructor <;> simp only [cellPoint, markLeft, markRight, Rat.cast_mul, Rat.cast_sub, Rat.cast_ofNat] <;> ring

private lemma cell_monotone (i : ℕ) : Monotone (cellPoint i) := by
  intro a b h
  dsimp only [cellPoint]
  linarith

private lemma mark_cell_approx {i : ℕ} (hi : i < 15) :
    |(∫ w in (markCut i : ℝ)..(markCut (i + 1) : ℝ), markIntegrand w) - (markCellValue i : ℝ)| ≤
      41 * (residualBudget : ℝ) := by
  obtain ⟨ha, hab, hb, hlo, hhi⟩ := mark_cell_domain hi
  obtain ⟨hLeft, hRight⟩ := mark_cell_ends i
  let a : ℝ := markLeft i
  let b : ℝ := markRight i
  let F := fun y => markIntegrand (cellPoint (13 + i) y)
  let P := markPolynomial i
  have hMap : Set.MapsTo (cellPoint (13 + i)) (Set.Icc a b)
      (Set.Icc ((criticalU : ℝ) / 2) ((criticalU : ℝ) - 1)) := by
    intro y hy
    exact ⟨hlo.trans (hLeft ▸ cell_monotone _ hy.1),
      (cell_monotone _ hy.2).trans (hRight.trans_le hhi)⟩
  have hF : IntervalIntegrable F volume a b :=
    (mark_continuous.comp (cell_continuous _).continuousOn hMap).intervalIntegrable_of_Icc hab
  have hP : IntervalIntegrable P volume a b := (polyEval_continuous _ _).intervalIntegrable _ _
  have hInt := integral_sub_bound hab hF hP fun y hy =>
    mark_approx hi ⟨ha.trans hy.1, hy.2.trans hb⟩ (by linarith [(hMap hy).2])
  have hValue : (markCellValue i : ℝ) = (1 / 8 : ℝ) * ∫ y in a..b, P y := by
    simp only [markCellValue, Rat.cast_div, Rat.cast_ofNat, cast_polyIntegral,
      ← integral_polyEval, a, b, P, markPolynomial]
    ring
  rw [← hLeft, ← hRight, cell_integral, hValue, ← mul_sub, abs_mul,
    abs_of_nonneg (by norm_num : 0 ≤ (1 / 8 : ℝ))]
  calc
    _ ≤ (1 / 8 : ℝ) * (41 * (residualBudget : ℝ) * (b - a)) :=
      mul_le_mul_of_nonneg_left hInt (by norm_num)
    _ = 41 * (residualBudget : ℝ) * ((b - a) / 8) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by norm_num [residualBudget]) (by linarith)

private lemma mark_partition : sr2MarkIntegral (criticalU : ℝ) =
    ∑ i ∈ range 15, ∫ w in (markCut i : ℝ)..(markCut (i + 1) : ℝ), markIntegrand w := by
  have hSum := intervalIntegral.sum_integral_adjacent_intervals (n := 15)
    (a := fun i => (markCut i : ℝ)) (f := markIntegrand) (μ := volume) (by
      intro i hi
      obtain ⟨_, hab, _, hlo, hhi⟩ := mark_cell_domain hi
      obtain ⟨hLeft, hRight⟩ := mark_cell_ends i
      have hm : (markCut i : ℝ) ≤ (markCut (i + 1) : ℝ) := by
        rw [← hLeft, ← hRight]
        exact cell_monotone _ hab
      exact (mark_continuous.mono (Set.uIcc_subset_Icc ⟨hlo, hm.trans hhi⟩ ⟨hlo.trans hm, hhi⟩)).intervalIntegrable)
  rw [show (markCut 0 : ℝ) = (criticalU : ℝ) / 2 by exact_mod_cast mark_cut_start,
    show (markCut 15 : ℝ) = (criticalU : ℝ) - 1 by exact_mod_cast mark_cut_end] at hSum
  exact hSum.symm

lemma mark_enclosure :
    56145873041977742 / (10 : ℝ)^17 ≤ sr2MarkIntegral (1 / sr2T₀) ∧
    sr2MarkIntegral (1 / sr2T₀) ≤ 56145873041977743 / (10 : ℝ)^17 := by
  have hError : |sr2MarkIntegral (criticalU : ℝ) - (markValue : ℝ)| ≤ 1 / (10 : ℝ)^19 := by
    rw [mark_partition]
    simp only [markValue, Rat.cast_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i hi => mark_cell_approx (mem_range.mp hi))).trans ?_)
    norm_num [residualBudget]
  have hlo : 561458730419777421 / (10 : ℝ)^18 ≤ (markValue : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr mark_value_checked.1
  have hhi : (markValue : ℝ) ≤ 561458730419777429 / (10 : ℝ)^18 := by
    simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr mark_value_checked.2
  rw [← criticalU_eq]
  exact ⟨by linarith only [hlo, (abs_le.mp hError).1], by linarith only [hhi, (abs_le.mp hError).2]⟩

end
end Goldbach.SieveRange2Buchstab
