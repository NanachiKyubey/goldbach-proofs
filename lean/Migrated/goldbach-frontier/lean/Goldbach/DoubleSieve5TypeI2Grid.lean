import Goldbach.DoubleSieve5TypeI2Shell
import Goldbach.DoubleSieve5TypeI2ShellRetained
import Goldbach.DoubleSieve5TypeI2GridCells
import Goldbach.DoubleSieve5LocalFourierAuxMasks
import Goldbach.MajorArcGRHAux

namespace Goldbach.DoubleSieve5TypeI2Grid

open Finset Set MeasureTheory Function
open scoped Classical

noncomputable section

open DS5Plan

theorem continuous_boxSumWith (X : ℕ) (b : TwoSmoothBox) (mask : ℕ → ℕ → ℕ → Prop) :
    Continuous (boxSumWith X b mask) := by
  unfold boxSumWith
  refine continuous_finsetSum _ fun n _ => continuous_finsetSum _ fun v _ =>
    continuous_finsetSum _ fun w _ => ?_
  split_ifs
  · unfold e
    fun_prop
  · exact continuous_const

theorem smooth_norm_le {X n : ℕ} {D : ℝ} (hn : n ∈ dyad X D) (withLog : Bool) :
    ‖smooth withLog n‖ ≤ L X := by
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
  have hlo' : 1 ≤ (n : ℝ) := by exact_mod_cast hlo
  have hhi' : (n : ℝ) ≤ 2 * x X := by unfold x; exact_mod_cast hhi
  have hlog := Real.log_nonneg (hlo'.trans hhi')
  cases withLog
  · simp [L, smooth, hlog]
  · simp only [smooth, if_true, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hlo')]
    exact (Real.log_le_log (by positivity) hhi').trans (by unfold L; linarith)

theorem boxSum_sub_le {X : ℕ} {b : TwoSmoothBox} {K U : ℝ}
    (hbox : FixedBox X b K) (hU : 0 ≤ U) (hc : ∀ n ∈ dyad X b.short, ‖b.c n‖ ≤ U)
    (α β : ℝ) :
    ‖boxSum X b α - boxSum X b β‖ ≤ 32 * Real.pi * K * U * L X ^ 2 * x X ^ 2 * |α - β| := by
  have hx : 0 ≤ x X := by unfold x; positivity
  let H := U * L X ^ 2 * (4 * Real.pi * x X * |α - β|)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hcount {D : ℝ} (hD : 0 ≤ D) : ((dyad X D).card : ℝ) ≤ 2 * D := by
    simpa using DoubleSieve5LocalFourier.masked_dyad_card_le X 1 hD (by decide)
      (s := dyad X D) (fun _ h => h) (fun n _ => one_dvd n)
  have hprod : ((dyad X b.short).card : ℝ) * (dyad X b.left).card * (dyad X b.right).card ≤
      8 * (K * x X) := calc
    _ ≤ (2 * b.short) * (2 * b.left) * (2 * b.right) :=
      mul_le_mul (mul_le_mul (hcount (by linarith only [hbox.1]))
        (hcount (by linarith only [hbox.2.1])) (Nat.cast_nonneg _) (by linarith only [hbox.1]))
        (hcount (by linarith only [hbox.2.2.1])) (Nat.cast_nonneg _)
        (by have := hbox.1; have := hbox.2.1; positivity)
    _ = 8 * (b.short * b.left * b.right) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbox.2.2.2.2.1 (by norm_num)
  unfold boxSum boxSumWith
  simp_rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ n ∈ dyad X b.short, ∑ v ∈ dyad X b.left, ∑ w ∈ dyad X b.right, H := by
      apply (norm_sum_le _ _).trans
      refine sum_le_sum fun n hn => (norm_sum_le _ _).trans (sum_le_sum fun v hv =>
        (norm_sum_le _ _).trans (sum_le_sum fun w hw => ?_))
      split_ifs with hcut
      · rw [← mul_sub, norm_mul, norm_mul, norm_mul]
        have hnvw : ((n * v * w : ℕ) : ℝ) ≤ 2 * x X := by unfold x; exact_mod_cast hcut.2.2.2.2.1
        have hphase : ‖e ((n * v * w : ℕ) * α) - e ((n * v * w : ℕ) * β)‖ ≤
            4 * Real.pi * x X * |α - β| := calc
          _ ≤ 2 * Real.pi * |((n * v * w : ℕ) : ℝ) * α - (n * v * w : ℕ) * β| :=
            norm_e_sub_e_le _ _
          _ = ((n * v * w : ℕ) : ℝ) * (2 * Real.pi * |α - β|) := by
            rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]; ring
          _ ≤ (2 * x X) * (2 * Real.pi * |α - β|) :=
            mul_le_mul_of_nonneg_right hnvw (by positivity)
          _ = _ := by ring
        have hL := (norm_nonneg _).trans (smooth_norm_le hv b.leftLog)
        calc
          _ ≤ U * L X * L X * (4 * Real.pi * x X * |α - β|) :=
            mul_le_mul (mul_le_mul (mul_le_mul (hc _ hn) (smooth_norm_le hv _)
              (norm_nonneg _) hU) (smooth_norm_le hw _) (norm_nonneg _) (by positivity))
              hphase (norm_nonneg _) (by positivity)
          _ = H := by dsimp [H]; ring
      · simpa using hH
    _ = (((dyad X b.short).card : ℝ) * (dyad X b.left).card * (dyad X b.right).card) * H := by
      simp only [sum_const, nsmul_eq_mul]; ring
    _ ≤ (8 * (K * x X)) * H := mul_le_mul_of_nonneg_right hprod hH
    _ = _ := by dsimp [H]; ring

theorem ahat_sub_le {X : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc X (Y X)) (α β : ℝ) :
    ‖srAhat A α - srAhat A β‖ ≤ 4 * Real.pi * x X * m A * |α - β| := by
  rw [srAhat, srAhat, ← sum_sub_distrib]
  calc
    _ ≤ ∑ n ∈ A, ‖e ((n : ℝ) * α) - e ((n : ℝ) * β)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ A, 4 * Real.pi * x X * |α - β| := by
      refine sum_le_sum fun n hn => (norm_e_sub_e_le _ _).trans ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
      have hn' : (n : ℝ) ≤ 2 * x X := by unfold x; exact_mod_cast (Finset.mem_Icc.mp (hA hn)).2
      calc
        _ = (n : ℝ) * (2 * Real.pi * |α - β|) := by ring
        _ ≤ (2 * x X) * (2 * Real.pi * |α - β|) := mul_le_mul_of_nonneg_right hn' (by positivity)
        _ = _ := by ring
    _ = _ := by rw [sum_const, nsmul_eq_mul, m]; ring

theorem sample_square_le {X : ℕ} {I : Finset ℕ} {S : Set ℝ} {T : ℝ → ℂ} {E : ℝ}
    (hI : I ⊆ grid (P X)) (hT : Continuous T) (hS : S ⊆ Set.Ico (0 : ℝ) 1)
    (hCells : ∀ k ∈ I, cell X k ⊆ S)
    (hE : ∀ k ∈ I, ∀ α ∈ cell X k, ‖T (α_k X k) - T α‖ ≤ E) :
    gridMean (P X) I T ≤ 2 * (∫ α in S, ‖T α‖ ^ 2) + 2 * E ^ 2 := by
  let f := fun α => ‖T α‖ ^ (2 : ℕ)
  have hp := SieveRangeLevels.P_pos X
  have hf₀ : ∀ α, 0 ≤ f α := fun _ => sq_nonneg _
  have hf : IntegrableOn f (Set.Ico (0 : ℝ) 1) :=
    ((hT.norm.pow 2).integrableOn_Icc).mono_set Set.Ico_subset_Icc_self
  have hvol (k : ℕ) : volume.real (cell X k) = 1 / (P X : ℝ) := by
    rw [Measure.real, cell, Real.volume_Ico]
    have heq : α_k X (k + 1) - α_k X k = 1 / (P X : ℝ) := by
      simp only [α_k, gridPoint, Nat.cast_add, Nat.cast_one, add_div, add_sub_cancel_left]
    rw [heq, ENNReal.toReal_ofReal (by positivity)]
  have hsample (k : ℕ) (hk : k ∈ I) :
      f (α_k X k) / (P X : ℝ) ≤ (∫ α in cell X k, 2 * f α) + 2 * E ^ 2 / (P X : ℝ) := by
    have hfi := hf.mono_set (cell_subset (hI hk))
    have hfin : IsFiniteMeasure (volume.restrict (cell X k)) :=
      isFiniteMeasure_restrict.mpr (by rw [cell, Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
    have hmono : (∫ _α in cell X k, f (α_k X k)) ≤
        ∫ α in cell X k, 2 * f α + 2 * E ^ 2 := by
      apply setIntegral_mono_on (integrable_const _) ((hfi.const_mul _).add (integrable_const _))
        measurableSet_Ico
      intro α hα
      have hnorm : ‖T (α_k X k)‖ ≤ ‖T α‖ + E := by
        calc
          _ = ‖T α + (T (α_k X k) - T α)‖ := by rw [add_sub_cancel]
          _ ≤ ‖T α‖ + ‖T (α_k X k) - T α‖ := norm_add_le _ _
          _ ≤ _ := add_le_add (le_refl _) (hE k hk α hα)
      exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans (by dsimp [f]; nlinarith [sq_nonneg (‖T α‖ - E)])
    have hfi' : IntegrableOn (fun α => 2 * f α) (cell X k) := hfi.const_mul 2
    have hEi : IntegrableOn (fun _ : ℝ => 2 * E ^ 2) (cell X k) := integrable_const _
    rw [integral_add hfi' hEi, setIntegral_const, setIntegral_const, hvol] at hmono
    simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using hmono
  have hsub : (⋃ k ∈ I, cell X k) ⊆ S := by
    simp only [Set.iUnion_subset_iff]; exact hCells
  have hsum : (∑ k ∈ I, ∫ α in cell X k, 2 * f α) ≤ 2 * ∫ α in S, f α := by
    rw [← integral_biUnion_finset I (s := cell X) (fun _ _ => measurableSet_Ico)
      (fun _ _ _ _ hij => cell_pairwise X hij) (fun k hk => (hf.mono_set (cell_subset (hI hk))).const_mul 2),
      integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (setIntegral_mono_set (hf.mono_set hS) (ae_of_all _ hf₀) hsub.eventuallyLE) (by norm_num)
  calc
    _ = ∑ k ∈ I, f (α_k X k) / (P X : ℝ) := by rw [gridMean, sum_div]; rfl
    _ ≤ ∑ k ∈ I, ((∫ α in cell X k, 2 * f α) + 2 * E ^ 2 / (P X : ℝ)) :=
      sum_le_sum hsample
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      refine add_le_add hsum ?_
      have hc : (I.card : ℝ) ≤ (P X : ℝ) := by
        exact_mod_cast (Finset.card_le_card hI).trans_eq (Finset.card_range _)
      calc
        _ ≤ (P X : ℝ) * (2 * E ^ 2 / (P X : ℝ)) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
        _ = _ := by field_simp

end

end Goldbach.DoubleSieve5TypeI2Grid

namespace Goldbach

open Finset Set MeasureTheory
open scoped Classical

noncomputable section

open DS5Plan DoubleSieve5TypeI2Grid

/-- Transfer the circle estimate to the exact normalized grid mean in the piece engine. -/
theorem ds5_grid_transfer : DS5Plan.gridTransfer := by
  intro hcircle H a σ ρ K family ha hσ hρ hρa hK hf
  obtain ⟨δ, C, hδ, hC, X₀, hX₀, hcirc⟩ :=
    hcircle H a σ (ρ / 2) (1 / 2) K family ha hσ (by positivity)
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
      _ = _ := by rw [← Real.rpow_add hx₀]; dsimp [M]; ring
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


/-- With the two circle bounds supplied, the resulting statement is the exact
hypothesis accepted by the piece engine. -/
theorem ds5_typeI2_grid_of_bounds
    (hLarge : DoubleSieve5TypeI2Shell.LargeSideEstimate)
    (hShell : DoubleSieve5TypeI2Shell.RetainedShellEstimate) : DS5Plan.typeI2Grid :=
  ds5_grid_transfer (ds5_typeI2_circle_of_bounds hLarge hShell)

/-- Theorem 1B on the assigned grid, in the form used by the piece engine. -/
theorem ds5_typeI2_grid : DS5Plan.typeI2Grid :=
  ds5_grid_transfer ds5_typeI2_circle

end

end Goldbach
