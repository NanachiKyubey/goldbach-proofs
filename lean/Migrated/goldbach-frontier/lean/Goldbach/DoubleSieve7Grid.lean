import Goldbach.DoubleSieve7Circle

import Goldbach.DoubleSieve5TypeI2Grid

namespace Goldbach

open Finset Set MeasureTheory
open scoped Classical

noncomputable section

open DS5Plan DoubleSieve5TypeI2Grid

/-- Transfer the strict quarter-cutoff circle estimate to the exact grid mean. -/
theorem ds7_grid_transfer : DS7.spectralTypeI2Circle → DS7.spectralTypeI2Grid := by
  intro hcircle hP H a σ ρ K family ha hσ hρ hρa hK hf
  obtain ⟨δ, C, hδ, hC, X₀, hX₀, hcirc⟩ :=
    hcircle hP H a σ (ρ / 2) (1 / 2) K family ha hσ (by positivity)
      (lt_trans (by linarith) hρa) (by norm_num) hK hf
  obtain ⟨U, hU, hcoeff⟩ := hf (1 / 8) (by norm_num)
  obtain ⟨X₁, _, hsize⟩ := ps_log_budget_of 2 (ρ / 2) 0 (by positivity)
  obtain ⟨X₂, _, heta⟩ := ps_log_budget_of (8 * Real.pi) 1 5 (by norm_num)
  obtain ⟨X₃, _, hlog⟩ := ps_log_budget_of 1 (1 / 8) 2 (by norm_num)
  let N := max X₀ (max X₁ (max X₂ X₃))
  let ε := min δ (1 / 2)
  let M := 2 * Real.pi * K * U
  refine ⟨ε, 2 * C + 2 * M ^ 2, lt_min hδ (by norm_num), by positivity, N, by omega, ?_⟩
  intro X hX A b hA hm hb hbox hshort
  have hX' : 3 ≤ X := by dsimp [N] at hX; omega
  have hx : 1 ≤ x X := by unfold x; exact_mod_cast (show 1 ≤ X by omega)
  have hx₀ := zero_lt_one.trans_le hx
  have hp := SieveRangeLevels.P_pos X
  have hρsize : (2 : ℝ) ≤ x X ^ (ρ / 2) := by
    simpa using hsize X (by dsimp [N] at hX; omega)
  have hradius : x X ^ (ρ / 2) ≤ x X ^ ρ - 1 := by
    have heq : (x X ^ (ρ / 2)) ^ (2 : ℕ) = x X ^ ρ := by
      rw [sq, ← Real.rpow_add hx₀]
      congr 1
      ring
    nlinarith only [heq, hρsize, sq_nonneg (x X ^ (ρ / 2) - 2)]
  have heta' : 8 * Real.pi * L X ^ 5 ≤ x X := by
    simpa [abs_of_pos (by positivity : 0 < 8 * Real.pi)] using heta X (by dsimp [N] at hX; omega)
  have hpx : x X ^ 2 ≤ (P X : ℝ) := by nlinarith only [grid_size X, sq_nonneg (x X)]
  have hstep : 4 * Real.pi * x X * (1 / (P X : ℝ)) ≤ srEta X / 2 := by
    have hl := SieveRangeLevels.L_pos hx
    rw [srEta]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    apply (le_div_iff₀ (pow_pos hl _)).2
    have hh := mul_le_mul_of_nonneg_right heta' hx₀.le
    rw [mul_comm (4 * Real.pi * x X), div_eq_mul_inv (1 : ℝ), one_mul]
    calc
      _ = (8 * Real.pi * L X ^ 5 * x X) / (P X : ℝ) := by ring
      _ ≤ _ := (div_le_iff₀ hp).2 (by nlinarith only [hh, hpx])
  let S := DS5Plan.spectrum X A (1 / 2) (x X ^ (ρ / 2)) (gridArc X)
  have hS : S ⊆ Set.Ico (0 : ℝ) 1 := fun _ h => h.1
  have hs : ∀ k ∈ srUpper X A (x X ^ ρ), cell X k ⊆ S := by
    intro k hk α hα
    obtain ⟨hks, hkb⟩ := Finset.mem_filter.mp hk
    obtain ⟨hkg, hka⟩ := Finset.mem_filter.mp hks
    rw [SieveRangeLevels.gridFourier_eq] at hka
    refine ⟨cell_subset hkg hα, ?_, ?_⟩
    · have hend : ‖srAhat A (α_k X k) - srAhat A α‖ ≤ srEta X * m A / 2 := calc
        _ ≤ 4 * Real.pi * x X * m A * |α - α_k X k| := by
          rw [norm_sub_rev]
          exact ahat_sub_le hA _ _
        _ ≤ 4 * Real.pi * x X * m A * (1 / (P X : ℝ)) :=
          mul_le_mul_of_nonneg_left (cell_distance hα) (by unfold x m; positivity)
        _ = (4 * Real.pi * x X * (1 / (P X : ℝ))) * m A := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right hstep (by unfold m; positivity)).trans_eq (by ring)
      linarith only [hka, (norm_sub_norm_le (srAhat A (α_k X k)) (srAhat A α)).trans hend]
    · rw [gridArc_eq hα]
      exact hradius.trans ((sub_le_sub_right hkb 1).trans (cellArc_height hX' hα))
  have he : ∀ k : ℕ, ∀ α ∈ cell X k,
      ‖boxSum X b (α_k X k) - boxSum X b α‖ ≤ M * x X ^ (1 / 4 : ℝ) := by
    intro k α hα
    have hc := (hcoeff X b hX' hb).1
    have hl : L X ^ 2 ≤ x X ^ (1 / 8 : ℝ) := by
      simpa using hlog X (by dsimp [N] at hX; omega)
    have hpc : x X ^ 2 / (P X : ℝ) ≤ 1 / 16 :=
      (div_le_iff₀ hp).2 (by linarith only [grid_size X])
    have hd : |α_k X k - α| ≤ 1 / (P X : ℝ) := by rw [abs_sub_comm]; exact cell_distance hα
    calc
      _ ≤ _ := boxSum_sub_le hbox (by positivity : 0 ≤ U * x X ^ (1 / 8 : ℝ)) hc _ _
      _ ≤ 32 * Real.pi * K * (U * x X ^ (1 / 8 : ℝ)) * L X ^ 2 * x X ^ 2 * (1 / (P X : ℝ)) :=
        mul_le_mul_of_nonneg_left hd (by positivity)
      _ = (32 * Real.pi * K * U) * (x X ^ (1 / 8 : ℝ) * L X ^ 2) *
          (x X ^ 2 / (P X : ℝ)) := by ring
      _ ≤ (32 * Real.pi * K * U) * (x X ^ (1 / 8 : ℝ) * x X ^ (1 / 8 : ℝ)) * (1 / 16) := by
        gcongr
      _ = _ := by
        rw [← Real.rpow_add hx₀, show (1 / 8 : ℝ) + 1 / 8 = 1 / 4 by norm_num]
        dsimp [M]
        ring
  have hi := hcirc X (by dsimp [N] at hX; omega) A b (gridArc X) hA hm hb hbox hshort
    (gridArc_wide hX') (measurable_grid_spectrum _ _ _ _)
  have hpow (γ : ℝ) (hγ : ε ≤ γ) : x X ^ (1 - γ) ≤ x X ^ (1 - ε) :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  calc
    _ ≤ 2 * (∫ α in S, ‖boxSum X b α‖ ^ 2) + 2 * (M * x X ^ (1 / 4 : ℝ)) ^ 2 :=
      sample_square_le (fun _ hk => (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1)
        (continuous_boxSumWith _ _ _) hS hs (fun k _ => he k)
    _ ≤ 2 * (C * x X ^ (1 - δ)) + 2 * (M * x X ^ (1 / 4 : ℝ)) ^ 2 := by linarith only [hi]
    _ = 2 * C * x X ^ (1 - δ) + 2 * M ^ 2 * x X ^ (1 - (1 / 2 : ℝ)) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hx₀.le]
      push_cast
      ring_nf
    _ ≤ (2 * C + 2 * M ^ 2) * x X ^ (1 - ε) := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (hpow δ (min_le_left _ _)) (by positivity))
        (mul_le_mul_of_nonneg_left (hpow (1 / 2) (min_le_right _ _)) (by positivity))
end

/-- Theorem 1 on the grid for the half-exponent classical-sum input. -/
theorem ds7_typeI2_grid : DS7.spectralTypeI2Grid :=
  ds7_grid_transfer ds7_typeI2_circle

end Goldbach
