import Goldbach.DoubleSieve6AnalyticEnergy
import Goldbach.DoubleSieve6AnalyticEnergyGridCells
import Goldbach.DoubleSieve6AnalyticEnergyShell
import Batteries.Tactic.OpenPrivate

/-! Type I₂ on the rich spectrum of a higher-energy target. -/

namespace Goldbach.DS6

open Finset MeasureTheory DS5Plan EnergySeventh DoubleSieve5TypeI2Grid DoubleSieve5TypeI2Shell
open scoped Classical

noncomputable section

open private average_squared from Goldbach.SieveRangePieces

/-- The higher moment bounds both the density and the reciprocal-height
second moment of the upper spectrum. -/
theorem energy_spectrum_budgets (k : ℕ) (hk : 1 ≤ k) (a ρ d : ℝ)
    (hρ : 0 ≤ ρ) (hd : 0 < d) :
    sr2Eventually fun X => ∀ A : Finset ℕ, EnergyTarget X a k A →
      let S := srUpper X A (x X ^ ρ)
      (S.card : ℝ) / P X ≤ x X ^ (d - a) ∧
      srAvg X S (fun j => (x X / B_k X j) ^ 2) ≤
        x X ^ (1 + d) * (1 / x X ^ ρ + 1 / x X ^ a) := by
  obtain ⟨Xe, hXe, hEnergy⟩ := level_energy7 (d / 2) (half_pos hd) k hk
  obtain ⟨Xl, _, hLog⟩ := ps_log_budget_of 1 (d / 2) (10 * k) (half_pos hd)
  refine ⟨max Xe Xl, hXe.trans (le_max_left _ _), ?_⟩
  intro X hX A hA
  have hX3 : 3 ≤ X := by omega
  have hx₁ := SieveRangeClosing.one_le_x hX3
  have hx := zero_lt_one.trans_le hx₁
  have hM := hA.effective_size
  have hM₀ : 0 < effSize k A := effSize_pos hA.2.1
  have hM' : 1 / effSize k A ≤ 1 / x X ^ a :=
    one_div_le_one_div_of_le (Real.rpow_pos_of_pos hx _) hM
  have hL : L X ^ (10 * k) ≤ x X ^ (d / 2) := by
    simpa using hLog X (by omega)
  obtain ⟨hkX, hAt⟩ := hEnergy X (by omega)
  let S := srUpper X A (x X ^ ρ)
  refine ⟨?_, ?_⟩
  · calc
      _ ≤ ((srSpec X A).card : ℝ) / P X :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) (Nat.cast_nonneg _)
      _ ≤ 1 / (srEta X ^ (2 * k) * effSize k A) := spectrum_size7 hX3 hkX hA.2.1 hA.support
      _ = L X ^ (10 * k) * (1 / effSize k A) := by
        rw [← one_div_mul_one_div, eta_pow_inv]
      _ ≤ x X ^ (d / 2) * (1 / x X ^ a) := mul_le_mul hL hM' (by positivity) (by positivity)
      _ = x X ^ (d / 2 - a) := by rw [mul_one_div, ← Real.rpow_sub hx]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith)
  · calc
      _ ≤ x X ^ (1 + d / 2) / srEta X ^ (2 * k) * (1 / x X ^ ρ + 1 / effSize k A) :=
        hAt A hA.2.1 hA.support _ (Real.one_le_rpow hx₁ hρ)
      _ = (x X ^ (1 + d / 2) * L X ^ (10 * k)) * (1 / x X ^ ρ + 1 / effSize k A) := by
        rw [div_eq_mul_one_div, eta_pow_inv]
      _ ≤ (x X ^ (1 + d / 2) * x X ^ (d / 2)) * (1 / x X ^ ρ + 1 / x X ^ a) := by gcongr
      _ = _ := by
        rw [← Real.rpow_add hx, show 1 + d / 2 + d / 2 = 1 + d by ring]

private theorem sample_box {K : ℝ} {family : ℕ → Set TwoSmoothBox}
    (hK : 1 ≤ K) (hf : HasMaskedTwists family) :
    ∃ M : ℝ, 0 < M ∧ sr2Eventually fun X =>
      ∀ (I : Finset ℕ) (b : TwoSmoothBox), I ⊆ grid (P X) → b ∈ family X → FixedBox X b K →
      gridMean (P X) I (boxSum X b) ≤
        2 * (∫ α in gridRegion X I, ‖boxSum X b α‖ ^ 2) + 2 * M ^ 2 * x X ^ (1 / 2 : ℝ) := by
  obtain ⟨U, hU, hcoeff⟩ := hf (1 / 8) (by norm_num)
  obtain ⟨X₁, hX₁, hlog⟩ := ps_log_budget_of 1 (1 / 8) 2 (by norm_num)
  let M := 2 * Real.pi * K * U
  have hK₀ := zero_lt_one.trans_le hK
  refine ⟨M, by dsimp [M]; positivity, X₁, hX₁, ?_⟩
  intro X hX I b hI hb hbox
  have hX3 := hX₁.trans hX
  have hx := SieveRangeClosing.x_pos hX3
  have hP := SieveRangeLevels.P_pos X
  have hL : L X ^ 2 ≤ x X ^ (1 / 8 : ℝ) := by simpa using hlog X hX
  have hpc : x X ^ 2 / (P X : ℝ) ≤ 1 / 16 :=
    (div_le_iff₀ hP).2 (by linarith only [grid_size X])
  have hE (j : ℕ) (_ : j ∈ I) (α : ℝ) (hα : α ∈ cell X j) :
      ‖boxSum X b (α_k X j) - boxSum X b α‖ ≤ M * x X ^ (1 / 4 : ℝ) := by
    calc
      _ ≤ 32 * Real.pi * K * (U * x X ^ (1 / 8 : ℝ)) * L X ^ 2 * x X ^ 2 * (1 / (P X : ℝ)) := by
        have hdist : |α_k X j - α| ≤ 1 / (P X : ℝ) := by rw [abs_sub_comm]; exact cell_distance hα
        exact (boxSum_sub_le hbox (by positivity) (hcoeff X b hX3 hb).1 _ _).trans
          (mul_le_mul_of_nonneg_left hdist (by positivity))
      _ = (32 * Real.pi * K * U) * (x X ^ (1 / 8 : ℝ) * L X ^ 2) * (x X ^ 2 / (P X : ℝ)) := by ring
      _ ≤ (32 * Real.pi * K * U) * (x X ^ (1 / 8 : ℝ) * x X ^ (1 / 8 : ℝ)) * (1 / 16) := by gcongr
      _ = _ := by rw [← Real.rpow_add hx]; norm_num; dsimp [M]; ring
  have h := sample_square_le hI (continuous_boxSum X b) (gridRegion_subset hI)
    (fun j hj α hα => Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hj, hα⟩⟩) hE
  refine h.trans_eq ?_
  rw [mul_pow, ← Real.rpow_mul_natCast hx.le]
  push_cast
  ring_nf

/-- Grid Type I₂ with (m^{2k}/E_k) as the effective target size. -/
theorem energy_typeI2_grid (H : DirichletLZerosOnLine) (k : ℕ) (hk : 1 ≤ k)
    {a σ K : ℝ} {family : ℕ → Set TwoSmoothBox} (ha : 1 / 8 < a) (ha' : a < 1 / 6)
    (hσ : 0 < σ) (hK : 1 ≤ K) (hf : HasMaskedTwists family) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ sr2Eventually fun X =>
      ∀ (A : Finset ℕ) (b : TwoSmoothBox), EnergyTarget X a k A →
        b ∈ family X → FixedBox X b K → b.short ≤ x X ^ (1 / 8 + a / 4 - σ) →
        gridMean (P X) (srUpper X A (x X ^ (1 / 60 : ℝ))) (boxSum X b) ≤ C * x X ^ (1 - δ) := by
  let ρ : ℝ := 1 / 60
  let r : ℝ := min a (min σ ρ) / 2000
  have hra : 2000 * r ≤ a := by dsimp [r]; linarith [min_le_left a (min σ ρ)]
  have hrσ : 2000 * r ≤ σ := by dsimp [r]; linarith [(min_le_right a _).trans (min_le_left σ ρ)]
  have hrρ : 2000 * r ≤ ρ := calc
    _ = min a (min σ ρ) := by dsimp only [r]; ring
    _ ≤ _ := (min_le_right a (min σ ρ)).trans (min_le_right σ ρ)
  have hρ : 0 < ρ := by norm_num [ρ]
  have hr : 0 < r := by
    exact div_pos (lt_min (by linarith) (lt_min hσ hρ)) (by norm_num)
  have hr' : r < 1 / 400 := by norm_num [ρ] at hrρ; linarith
  obtain ⟨Xb, _, hb⟩ := energy_spectrum_budgets k hk a ρ (r / 4) hρ.le (by positivity)
  obtain ⟨Xp, _, hp⟩ := eventually_large_side_pointwise (a := a) (r := r) (ε := r / 8)
    hρ hK (by positivity) hf
  obtain ⟨C, hC, Xt, _, ht⟩ := retained_square_of_charts H hr hr' hra hrσ ha' hK hf
  obtain ⟨M, hM, Xm, _, hm⟩ := sample_box hK hf
  obtain ⟨Xσ, _, hσSize⟩ := ps_log_budget_of (K + 1) (σ / 2) 0 (half_pos hσ)
  obtain ⟨Xq, _, hqSize⟩ := ps_log_budget_of (K + 1) (1 / 4) 0 (by norm_num)
  obtain ⟨Xρ, _, hρSize⟩ := ps_log_budget_of 2 ρ 0 hρ
  let X₀ := max 4 (max Xb (max Xp (max Xt (max Xm (max Xσ (max Xq Xρ))))))
  refine ⟨3 * r / 4, 6 + 2 * C + 2 * M ^ 2, by positivity, by positivity, X₀, by dsimp [X₀]; omega, ?_⟩
  intro X hX A b hA hFamily hBox hShort
  dsimp only [X₀] at hX
  have hX3 : 3 ≤ X := by omega
  have hx₁ := SieveRangeClosing.one_le_x hX3
  have hx := zero_lt_one.trans_le hx₁
  let S := srUpper X A (x X ^ ρ)
  have hS : S ⊆ grid (P X) := (filter_subset _ _).trans (filter_subset _ _)
  obtain ⟨hCard, hEnergy⟩ := hb X (by omega) A hA
  have hEnergy' : srAvg X S (fun j => (x X / B_k X j) ^ 2) ≤ 2 * x X ^ (1 - r) := calc
    _ ≤ x X ^ (1 + r / 4) * (1 / x X ^ ρ + 1 / x X ^ a) := hEnergy
    _ = x X ^ (1 + r / 4 - ρ) + x X ^ (1 + r / 4 - a) := by
      rw [mul_add, mul_one_div, mul_one_div, ← Real.rpow_sub hx, ← Real.rpow_sub hx]
    _ ≤ _ := by
      have h₁ := Real.rpow_le_rpow_of_exponent_le hx₁
        (show 1 + r / 4 - ρ ≤ 1 - r by linarith)
      have h₂ := Real.rpow_le_rpow_of_exponent_le hx₁
        (show 1 + r / 4 - a ≤ 1 - r by linarith)
      linarith only [h₁, h₂]
  have hscale : x X ^ (r / 4) * x X ^ (1 - r) = x X ^ (1 - 3 * r / 4) := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  change gridMean (P X) S (boxSum X b) ≤ _
  by_cases hLong : x X ^ ((1 - a) / 2 + r) < max b.left b.right
  · let u := (1 + a) / 2 - r
    have hcard' : (x X ^ u) ^ (2 : ℕ) * ((S.card : ℝ) / P X) ≤ x X ^ (1 - r) := calc
      _ ≤ (x X ^ u) ^ (2 : ℕ) * x X ^ (r / 4 - a) :=
        mul_le_mul_of_nonneg_left hCard (sq_nonneg _)
      _ = x X ^ (1 - 7 * r / 4) := by
        rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx]
        push_cast
        congr 1
        dsimp [u]
        ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith)
    calc
      _ ≤ 2 * (x X ^ (r / 8)) ^ 2 * ((x X ^ u) ^ 2 * ((S.card : ℝ) / P X) +
          srAvg X S (fun j => (x X / B_k X j) ^ 2)) := by
        apply average_squared
        intro j hj
        have hj' : α_k X j ∈ cell X j := ⟨le_rfl,
          div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self j) (SieveRangeLevels.P_pos X)⟩
        let d := cellArc X j (α_k X j)
        have heq : B X d = B_k X j := by simp [d, cellArc, B_k, B]
        have hB : x X ^ ρ ≤ B X d := heq ▸ (mem_filter.mp hj).2
        simpa only [heq] using hp X (by omega) b (α_k X j) d hFamily hBox hLong
          (cellArc_wide hX3 hj') hB
      _ ≤ 6 * x X ^ (1 - 3 * r / 4) := by
        rw [← Real.rpow_mul_natCast hx.le, show r / 8 * (2 : ℕ) = r / 4 by norm_num; ring]
        rw [← hscale]
        have h := mul_le_mul_of_nonneg_left (add_le_add hcard' hEnergy')
          (show 0 ≤ x X ^ (r / 4) by positivity)
        linarith only [h]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith only [hC, sq_nonneg M])
        (Real.rpow_nonneg hx.le _)
  · have hK₀ : 0 < K + 1 := by linarith
    have hKσ : K + 1 ≤ x X ^ (σ / 2) := by simpa [abs_of_pos hK₀] using hσSize X (by omega)
    have hKq : K + 1 ≤ x X ^ (1 / 4 : ℝ) := by simpa [abs_of_pos hK₀] using hqSize X (by omega)
    have hR : (2 : ℝ) ≤ x X ^ ρ := by simpa using hρSize X (by omega)
    obtain ⟨_, hSide⟩ := retainedSides_of_cutoff hx₁ hK hBox hr.le hra hrσ hKσ hKq hShort
      (le_of_not_gt hLong)
    obtain ⟨U, hU, hDis, hUnion, hc, hHeight⟩ :=
      gridRegion_charts (R := x X ^ ρ / 2) (by omega) hS (by
        intro j hj
        rw [show 2 * (x X ^ ρ / 2) = x X ^ ρ by ring, max_eq_right hR]
        exact (mem_filter.mp hj).2)
    have hVolume : (volume (gridRegion X S)).toReal ≤ x X ^ (r / 4 - a) := by
      change volume.real (gridRegion X S) ≤ _
      rw [gridRegion_volume]
      exact hCard
    have hHeight' := hHeight.trans (mul_le_mul_of_nonneg_left hEnergy' (by norm_num : (0 : ℝ) ≤ 4))
    have hRet := ht X (by omega) b (gridRegion X S) (x X ^ ρ / 2) U hFamily hBox hSide hShort
      (gridRegion_subset hS) hU hDis hUnion hc hVolume
      (by simpa only [← mul_assoc, show (4 : ℝ) * 2 = 8 by norm_num] using hHeight')
    have hSample := hm X (by omega) S b hS hFamily hBox
    have hError := Real.rpow_le_rpow_of_exponent_le hx₁ (show (1 / 2 : ℝ) ≤ 1 - 3 * r / 4 by linarith)
    have h₁ := mul_le_mul_of_nonneg_left hRet (by norm_num : (0 : ℝ) ≤ 2)
    have h₂ := mul_le_mul_of_nonneg_left hError (show 0 ≤ 2 * M ^ 2 by positivity)
    nlinarith only [hSample, h₁, h₂, Real.rpow_nonneg hx.le (1 - 3 * r / 4)]

end

end Goldbach.DS6
