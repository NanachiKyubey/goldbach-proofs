import Goldbach.DoubleSieve5MeanAuxCoarea
import Mathlib.MeasureTheory.Group.Prod

/-! Coarea on the full exponent product for a general signed or divisor-cover score. -/

namespace Goldbach.DS5Mean

open Finset MeasureTheory DS5Profile
open scoped Classical

noncomputable section

private def total {k : ℕ} (y : Fin k → ℝ) : ℝ := ∑ i, y i

private theorem total_measurable (k : ℕ) : Measurable (total (k := k)) :=
  Finset.measurable_sum univ fun i _ => measurable_pi_apply i

private def signedMassDomain {k : ℕ} (z a b : ℝ) : Set (Fin (k + 1) → ℝ) :=
  {y | (∀ i, z ≤ y i) ∧ total y ∈ Set.Ioc a b}

private theorem signedMassDomain_measurable {k : ℕ} (z a b : ℝ) :
    MeasurableSet (signedMassDomain (k := k) z a b) := by
  have hm : MeasurableSet (⋂ i : Fin (k + 1), {y : Fin (k + 1) → ℝ | z ≤ y i}) :=
    MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)
  exact (show signedMassDomain (k := k) z a b =
    (⋂ i : Fin (k + 1), {y : Fin (k + 1) → ℝ | z ≤ y i}) ∩
    total ⁻¹' Set.Ioc a b by ext y; simp [signedMassDomain]) ▸
      hm.inter (measurableSet_Ioc.preimage (total_measurable _))

/-- Signed mass in a window of total log exponent, with the reciprocal product density. -/
def signedExponentMass {k : ℕ} (z a b : ℝ) (F : (Fin (k + 1) → ℝ) → ℝ) (W : ℝ → ℝ) : ℝ :=
  ∫ y in signedMassDomain (k := k) z a b,
    W (total y) * F (fun i => y i / total y) / ∏ i, y i

private theorem exponent_integrable {k : ℕ} {z a b B C : ℝ} (hz : 0 < z)
    {F : (Fin (k + 1) → ℝ) → ℝ} (hF : Measurable F) (hB : ∀ y, |F y| ≤ B)
    {W : ℝ → ℝ} (hW : Measurable W) (hC : ∀ s ∈ Set.Ioc a b, |W s| ≤ C) :
    IntegrableOn (fun y : Fin (k + 1) → ℝ => W (total y) * F (fun i => y i / total y) / ∏ i, y i)
      (signedMassDomain z a b) := by
  let D : Set (Fin (k + 1) → ℝ) := signedMassDomain z a b
  let U : Set (Fin (k + 1) → ℝ) := Set.pi Set.univ (fun _ => Set.Icc z b)
  have hx : Measurable (fun y : Fin (k + 1) → ℝ => fun i => y i / total y) :=
    measurable_pi_iff.mpr fun i => (measurable_pi_apply i).div (total_measurable _)
  have hfun : Measurable (fun y : Fin (k + 1) → ℝ => W (total y) * F (fun i => y i / total y) / ∏ i, y i) :=
    ((hW.comp (total_measurable (k + 1))).mul (hF.comp hx)).div
      (Finset.measurable_prod univ fun i _ => measurable_pi_apply i)
  have hsub : D ⊆ U := by
    intro y hy
    apply Set.mem_pi.mpr
    intro i _
    exact ⟨hy.1 i, (single_le_sum (fun j _ => hz.le.trans (hy.1 j)) (mem_univ i)).trans hy.2.2⟩
  have hfinite : volume D ≠ ⊤ := ((measure_mono hsub).trans_lt
    (isCompact_univ_pi fun _ => isCompact_Icc).measure_lt_top).ne
  refine Measure.integrableOn_of_bounded (M := C * B / z ^ (k + 1)) hfinite hfun.aestronglyMeasurable ?_
  refine (ae_restrict_iff' (signedMassDomain_measurable z a b)).mpr (.of_forall fun y hy => ?_)
  have hp : 0 < ∏ i, y i := prod_pos (fun i _ => hz.trans_le (hy.1 i))
  have hpow : z ^ (k + 1) ≤ ∏ i, y i := by
    simpa only [prod_const, card_univ, Fintype.card_fin] using
      (prod_le_prod (s := (univ : Finset (Fin (k + 1)))) (fun _ _ => hz.le) (fun i _ => hy.1 i))
  have hBN : 0 ≤ B := (abs_nonneg _).trans (hB (fun _ => 0))
  have hCN : 0 ≤ C := (abs_nonneg _).trans (hC _ hy.2)
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hp]
  exact div_le_div₀ (mul_nonneg hCN hBN) (mul_le_mul (hC _ hy.2) (hB _) (abs_nonneg _) hCN)
    (pow_pos hz _) hpow

private def sumShear (k : ℕ) : ((Fin k → ℝ) × ℝ) ≃ᵐ ((Fin k → ℝ) × ℝ) where
  toEquiv := {
    toFun := fun p => (p.1, p.2 - total p.1)
    invFun := fun p => (p.1, p.2 + total p.1)
    left_inv := fun p => by simp
    right_inv := fun p => by simp }
  measurable_toFun := measurable_fst.prodMk (measurable_snd.sub ((total_measurable k).comp measurable_fst))
  measurable_invFun := measurable_fst.prodMk (measurable_snd.add ((total_measurable k).comp measurable_fst))

private theorem sumShear_preserving (k : ℕ) :
    MeasurePreserving (sumShear k) ((volume : Measure (Fin k → ℝ)).prod volume)
      ((volume : Measure (Fin k → ℝ)).prod volume) := by
  refine (MeasurePreserving.id volume).skew_product (g := fun y (s : ℝ) => s - total (k := k) y)
    (measurable_snd.sub ((total_measurable k).comp measurable_fst)) (.of_forall fun y => ?_)
  simpa only [sub_eq_add_neg] using (measurePreserving_add_right (volume : Measure ℝ) (-(total y))).map_eq

private def sumCoordinates (k : ℕ) : (ℝ × (Fin k → ℝ)) ≃ᵐ (Fin (k + 1) → ℝ) :=
  ((MeasurableEquiv.prodComm : (ℝ × (Fin k → ℝ)) ≃ᵐ ((Fin k → ℝ) × ℝ)).trans
      ((sumShear k).trans MeasurableEquiv.prodComm)).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) (Fin.last k)).symm

private theorem sumCoordinates_preserving (k : ℕ) :
    MeasurePreserving (sumCoordinates k) (volume.prod volume) volume := by
  exact (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) (Fin.last k)).symm.comp
    (Measure.measurePreserving_swap.comp ((sumShear_preserving k).comp Measure.measurePreserving_swap))

private theorem sumCoordinates_apply {k : ℕ} (s : ℝ) (x : Fin k → ℝ) :
    sumCoordinates k (s, x) = closeAt s x := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [sumCoordinates, sumShear, total, closeAt, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv, MeasurableEquiv.prodComm]
  · have h : (Fin.last k).succAbove j = j.castSucc := Fin.succAbove_last_apply _
    rw [← h]
    simp [sumCoordinates, sumShear, closeAt, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv, MeasurableEquiv.prodComm]

/-- Coarea for signed normalized scores and any bounded measurable mass window.
The factor `1/s` is the exact scaling of the eliminated-coordinate density. -/
theorem signedExponentMass_coarea {k : ℕ} {z a b B C : ℝ} (hz : 0 < z) (ha : 0 ≤ a)
    {F : (Fin (k + 1) → ℝ) → ℝ} (hF : Measurable F) (hB : ∀ y, |F y| ≤ B)
    {W : ℝ → ℝ} (hW : Measurable W) (hC : ∀ s ∈ Set.Ioc a b, |W s| ≤ C) :
    signedExponentMass z a b F W = ∫ s in Set.Ioc a b, (W s / s) * relativeSlice (z / s) F := by
  let D : Set (Fin (k + 1) → ℝ) := signedMassDomain z a b
  let f := D.indicator (fun y => W (total y) * F (fun i => y i / total y) / ∏ i, y i)
  have hfi : Integrable f := (integrable_indicator_iff (signedMassDomain_measurable z a b)).mpr
    (exponent_integrable hz hF hB hW hC)
  have hg : Integrable (fun p : ℝ × (Fin k → ℝ) => f (sumCoordinates k p)) (volume.prod volume) :=
    (sumCoordinates_preserving k).integrable_comp_of_integrable hfi
  unfold signedExponentMass
  rw [← integral_indicator (signedMassDomain_measurable z a b)]
  change (∫ y, f y) = _
  rw [← (sumCoordinates_preserving k).integral_comp', integral_prod _ hg, ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun s => by
    have htot (y : Fin k → ℝ) : total (sumCoordinates k (s, y)) = s :=
      (congrArg (@total (k + 1)) (sumCoordinates_apply s y)).trans (closeAt_sum s y)
    by_cases hs : s ∈ Set.Ioc a b
    · rw [Set.indicator_of_mem hs]
      have hpt (y : Fin k → ℝ) : f (sumCoordinates k (s, y)) = W s *
          (cutSlice s z).indicator (fun x : Fin k → ℝ => F (fun i => closeAt s x i / s) / ∏ i, closeAt s x i) y := by
        have he : sumCoordinates k (s, y) ∈ D ↔ y ∈ cutSlice s z := by
          change ((∀ i, z ≤ sumCoordinates k (s, y) i) ∧ total (sumCoordinates k (s, y)) ∈ Set.Ioc a b) ↔ _
          rw [htot, and_iff_left hs, sumCoordinates_apply]
          rfl
        unfold f
        by_cases hy : y ∈ cutSlice s z
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (he.mpr hy), htot, sumCoordinates_apply, mul_div_assoc]
        · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (he.not.mpr hy), mul_zero]
      simp_rw [hpt, integral_const_mul, integral_indicator (measurableSet_cutSlice s z),
        absoluteSlice_eq_relativeSlice (ha.trans_lt hs.1), ← mul_assoc, mul_one_div]
    · rw [Set.indicator_of_notMem hs]
      have hzero (y : Fin k → ℝ) : f (sumCoordinates k (s, y)) = 0 := by
        apply Set.indicator_of_notMem
        exact fun hy : sumCoordinates k (s, y) ∈ D => hs ((htot y) ▸ hy.2)
      simp [hzero]

end

end Goldbach.DS5Mean
