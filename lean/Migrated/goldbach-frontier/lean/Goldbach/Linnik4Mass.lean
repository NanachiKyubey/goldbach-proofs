import Goldbach.Linnik4Defs
import Goldbach.Linnik4MassAuxBoxes
import Goldbach.Linnik4MassAuxIntegrated
import Goldbach.LinnikMassAuxClosing
import Goldbach.LinnikDeviationAuxCutoff

/-!
# 4D: the GRH mass estimate for an arbitrary family of small sets with row majorants

`lk4_mass_gen_of : lk4_mass_gen`. This is the proof of `lk_outside_mass_of` (module D) with the set
`bad (Y X)` replaced by an arbitrary measurable family `V X ⊆ [0,1)` of small measure, and the
output of `lk_row_majorant` replaced by the hypothesis `RowMajorant V`. The shell, the boxes and
the integrated row estimate are in `Linnik4MassAux*`; the weighted mass lemmas, the Schur estimate,
the step variance and the cutoff are imported unchanged. No hypothesis is left: the cutoff
`lk_cutoff` is the proved `Linnik.Deviation.cutoff_certificate`.
-/

namespace Goldbach

open Finset Filter Linnik LinnikMass Linnik4Mass MeasureTheory
open Linnik4 (RowMajorant)
open scoped Classical

noncomputable section

private lemma high_row_mass {V : ℕ → Set ℝ} {X M Z : ℕ} (hVX : MeasurableSet (V X))
    (hX : 3 ≤ X) (hZ : 1 ≤ Z) (ρ : Coeff)
    (hReal : ∀ α, (poly ρ α).im = 0) (hdiag : (Z : ℝ)*(ρ 0).re ≤ theta X / 2)
    (hint : (∫ α in shellOf V X, ‖F X α‖^2 * |row M Z ρ α - (Z : ℝ)^2*(ρ 0).re| ∂haar) ≤
      x X ^ (1+loss) * wiener ρ) :
    mass (shellOf V X ∩ {α | theta X * Z ≤ row M Z ρ α}) (F X) ≤
      2 * x X ^ (1+loss) * (wiener ρ / Z) * x X ^ slack := by
  let E := shellOf V X ∩ {α | theta X * Z ≤ row M Z ρ α}
  let D := (Z : ℝ)^2*(ρ 0).re
  let c := theta X * Z / 2
  have hZr : 0 < (Z : ℝ) := Nat.cast_pos.mpr hZ
  have hx := zero_lt_one.trans_le (one_le_x_of_three hX)
  have hθ : 0 < theta X := Real.rpow_pos_of_pos hx _
  have hc : 0 < c := by unfold c; positivity
  have hE : MeasurableSet E :=
    (measurableSet_shellOf hVX).inter
      (isClosed_le continuous_const (continuous_row M Z ρ hReal)).measurableSet
  have hrow (α : ℝ) (hα : α ∈ E) : c ≤ |row M Z ρ α - D| := by
    have hl : theta X * Z ≤ row M Z ρ α := hα.2
    have hdiag' := mul_le_mul_of_nonneg_left hdiag hZr.le
    have hle : c ≤ row M Z ρ α - D := by
      dsimp only [D, c]
      nlinarith only [hl, hdiag']
    exact hle.trans (le_abs_self _)
  have hf : Continuous (fun α => ‖F X α‖ ^ 2) := (continuous_F X).norm.pow 2
  have hr := (continuous_row M Z ρ hReal).sub (continuous_const (y := D))
  have hmul : mass E (F X) * c ≤ x X ^ (1+loss) * wiener ρ := by
    calc
      _ = ∫ α in E, ‖F X α‖^2 * c ∂haar := by rw [integral_mul_const]; rfl
      _ ≤ ∫ α in E, ‖F X α‖^2 * |row M Z ρ α - D| ∂haar :=
        integral_mono_ae (integrable_haar_restrict (hf.mul continuous_const) E)
          (integrable_haar_restrict (hf.mul hr.abs) E)
          ((ae_restrict_mem hE).mono (fun α hα => mul_le_mul_of_nonneg_left (hrow α hα) (sq_nonneg _)))
      _ ≤ ∫ α in shellOf V X, ‖F X α‖^2 * |row M Z ρ α - D| ∂haar :=
        integral_mono_measure (Measure.restrict_mono Set.inter_subset_left le_rfl)
          (Eventually.of_forall fun _ => by positivity) (integrable_haar_restrict (hf.mul hr.abs) _)
      _ ≤ _ := hint
  calc
    _ ≤ (x X ^ (1+loss) * wiener ρ) / c := (le_div_iff₀ hc).2 hmul
    _ = _ := by
      dsimp only [c, theta]
      rw [Real.rpow_neg hx.le]
      field_simp

theorem lk4_mass_gen_of : lk4_mass_gen := by
  intro V hV hBad hRow hGRH
  have hCutoff : lk_cutoff := Linnik.Deviation.cutoff_certificate
  have hVm : ∀ X, MeasurableSet (V X) := fun X => (hV X).1
  obtain ⟨C,hC,hMajor⟩ := hRow
  let κ := (3*rate-1)*shortMin/2
  refine ⟨21, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop 3, shell_gen_of hVm hBad hGRH, boxes_gen_of hVm hBad hGRH,
    integrated_row_gen_of hVm hBad hGRH, cutoff_for_rows hCutoff, hMajor,
    eventually_log_le (4*C) slack 1 (by norm_num [slack])] with
      X hX hShell hBoxes hIntegrated hCut hRowAt hlog
  obtain ⟨hShellMeas, hDiscard, _⟩ := hShell
  obtain ⟨n,T,hn,hT,hResidual⟩ := hBoxes
  have hx := one_le_x_of_three hX
  have hx₀ := zero_lt_one.trans_le hx
  choose ρ hReal hCoeff hDom hSupp hDiag hWiener using fun i : Fin n =>
    hRowAt (T i).N (hT i).2.2.2.1
  have hSupport (i : Fin n) : supported (ρ i) X :=
    fun k hk => (hSupp i k hk).trans hCut.1
  have hBudget : C * (ell (Y X) : ℝ) ≤ x X ^ slack / 2 := by
    have h := mul_le_mul_of_nonneg_left hCut.2 hC.le
    have hb : 4*C*L X ≤ x X ^ slack := by simpa [abs_of_pos (show 0 < 4*C by positivity)] using hlog
    linarith only [h, hb]
  have hSidePow (i : Fin n) (t : ℝ) (ht : t ≤ 0) :
      ((T i).N : ℝ)^t ≤ x X ^ (shortMin*t) :=
    (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hx₀ _) (hT i).2.2.2.1.1 ht).trans_eq
      (Real.rpow_mul hx₀.le _ _).symm
  have hDiagSmall (i : Fin n) : ((T i).N : ℝ)*((ρ i) 0).re ≤ theta X/2 := by
    let β := -shortMin*(3*rate-1)
    have hpow : ((T i).N : ℝ)^(-(3*rate-1)) ≤ x X ^ β := by
      convert hSidePow i (-(3*rate-1)) (by norm_num [rate]) using 1
      dsimp [β]
      ring_nf
    calc
      _ ≤ C * (ell (Y X) : ℝ) * ((T i).N : ℝ)^(-(3*rate-1)) := hDiag i
      _ ≤ (x X ^ slack / 2) * x X ^ β :=
        mul_le_mul hBudget hpow (by positivity) (by positivity)
      _ = x X ^ (slack+β) / 2 := by rw [div_mul_eq_mul_div, ← Real.rpow_add hx₀]
      _ ≤ _ := by
        unfold theta
        exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx
          (by norm_num [β, shortMin, shortMax, rate, slack])) (by norm_num)
  have hWienerSmall (i : Fin n) :
      wiener (ρ i) / (T i).N ≤ x X ^ (slack-κ) := by
    have hpow : ((T i).N : ℝ)^(-(3*rate-1)/2) ≤ x X ^ (-κ) := by
      convert hSidePow i (-(3*rate-1)/2) (by norm_num [rate]) using 1
      dsimp [κ]
      ring_nf
    have hB : C * (ell (Y X) : ℝ) ≤ x X ^ slack := by
      linarith only [hBudget, Real.rpow_nonneg hx₀.le slack]
    calc
      _ ≤ C * (ell (Y X) : ℝ) * ((T i).N : ℝ)^(-(3*rate-1)/2) := hWiener i
      _ ≤ x X ^ slack * x X ^ (-κ) := mul_le_mul hB hpow (by positivity) (by positivity)
      _ = _ := by rw [← Real.rpow_add hx₀, sub_eq_add_neg]
  let E (i : Fin n) := shellOf V X ∩ {α | theta X * (T i).N ≤ row (T i).M (T i).N (ρ i) α}
  let U := ⋃ i, E i
  let W := shellOf V X \ U
  have hE (i : Fin n) : MeasurableSet (E i) := hShellMeas.inter
    (isClosed_le continuous_const (continuous_row _ _ _ (hReal i))).measurableSet
  have hU : MeasurableSet U := MeasurableSet.iUnion hE
  have hUshell : U ⊆ shellOf V X := Set.iUnion_subset fun _ => Set.inter_subset_left
  have hW : MeasurableSet W := hShellMeas.diff hU
  have hWc : W ⊆ circle := Set.sdiff_subset.trans ((shellOf_subset V X).trans (hV X).2)
  have hHigh (i : Fin n) : mass (E i) (F X) ≤ 2 * x X ^ (1-saving-loss) := by
    obtain ⟨hM, hZ, _⟩ := hT i
    calc
      _ ≤ 2 * x X ^ (1+loss) * (wiener (ρ i) / (T i).N) * x X ^ slack :=
        high_row_mass (hVm X) hX hZ _ (hReal i) (hDiagSmall i)
          (hIntegrated (T i).M (T i).N (ρ i) hM hZ (side_le_X (hT i)) (hSupport i) (hReal i))
      _ ≤ 2 * x X ^ (1+loss) * x X ^ (slack-κ) * x X ^ slack := by gcongr; exact hWienerSmall i
      _ = 2 * x X ^ (1+loss+2*slack-κ) := by
        rw [mul_assoc 2, mul_assoc 2, ← Real.rpow_add hx₀, ← Real.rpow_add hx₀]
        congr 2
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx
        (by norm_num [κ, shortMin, shortMax, rate, slack, saving, loss])) (by norm_num)
  have hHighMass : mass U (F X) ≤ 2 * x X ^ (1-saving) := by
    calc
      _ ≤ ∑ i, mass (E i) (F X) := mass_iUnion_le E hE _ (continuous_F X)
      _ ≤ ∑ _i : Fin n, 2 * x X ^ (1-saving-loss) := sum_le_sum fun i _ => hHigh i
      _ = (n : ℝ) * (2 * x X ^ (1-saving-loss)) := by rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
      _ ≤ x X ^ loss * (2 * x X ^ (1-saving-loss)) := mul_le_mul_of_nonneg_right hn (by positivity)
      _ = _ := by rw [mul_left_comm, ← Real.rpow_add hx₀]; congr 2; ring
  have hLowPiece (i : Fin n) : mass W (T i).val ≤ 8 * x X ^ (1-slack+6*loss) := by
    refine low_row_piece_mass hX (hT i) hW hWc (ρ i) (hCoeff i) fun α hα => ?_
    exact ⟨hDom i α (shellOf_subset V X hα.1),
      le_of_not_ge fun hrow => hα.2 (Set.mem_iUnion.mpr ⟨i, hα.1, hrow⟩)⟩
  have hSum : mass W (fun α => ∑ i, (T i).val α) ≤ 8 * x X ^ (1-slack+8*loss) := by
    have hcount : (∑ _i : Fin n, (1 : ℝ)) ≤ x X ^ loss := by
      simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using hn
    calc
      _ ≤ (x X ^ loss)^2 * (8 * x X ^ (1-slack+6*loss)) := by
        simpa only [Complex.ofReal_one, one_mul] using
          mass_weighted_sum_le univ (fun _ : Fin n => 1) (fun i => (T i).val) W
            (fun _ _ => zero_le_one) (fun i => continuous_piece (T i)) hcount (by positivity)
            (fun i _ => hLowPiece i)
      _ = _ := by
        rw [← Real.rpow_mul_natCast hx₀.le, mul_left_comm, ← Real.rpow_add hx₀]
        congr 2
        push_cast
        ring
  have hLowMass : mass W (F X) ≤ 18 * x X ^ (1-saving) := by
    have hsplit : F X = fun α => residual X T α + ∑ i, (T i).val α := by
      funext α
      rw [residual, sub_add_cancel]
    have hb := mass_add_le W (residual X T) (fun α => ∑ i, (T i).val α)
      (continuous_residual X T) (by fun_prop)
    rw [← hsplit] at hb
    have hres := (mass_mono (Set.sdiff_subset : W ⊆ shellOf V X) (continuous_residual X T)).trans
      hResidual
    have ht₁ := Real.rpow_le_rpow_of_exponent_le hx
      (show 1-slack ≤ 1-saving by norm_num [slack, saving])
    have ht₂ := Real.rpow_le_rpow_of_exponent_le hx
      (show 1-slack+8*loss ≤ 1-saving by norm_num [slack, saving, loss])
    linarith only [hb, hres, hSum, ht₁, ht₂]
  have hsplit := mass_partition hShellMeas (shellOf_subset V X) (continuous_F X)
  have hsplit' := mass_partition hU hUshell (continuous_F X)
  have ht := Real.rpow_le_rpow_of_exponent_le hx
    (show 1-slack/2 ≤ 1-saving by norm_num [slack, saving])
  linarith only [hsplit, hsplit', hHighMass, hLowMass, hDiscard, ht]

end
end Goldbach
