import Goldbach.DoubleSieve5ProfilesAuxStability
import Mathlib.MeasureTheory.Integral.Pi

/-! Expressing an iterated box slice in the eliminated-coordinate measure of the certificate. -/

namespace Goldbach.DS5Profile

open MeasureTheory Finset
open scoped Classical

noncomputable section

/-- Eliminate the last coordinate at an arbitrary total exponent. -/
def closeAt {k : ℕ} (s : ℝ) (y : Fin k → ℝ) : Fin (k + 1) → ℝ :=
  Fin.lastCases (s - ∑ i, y i) y

theorem closeAt_measurable {k : ℕ} (s : ℝ) (i : Fin (k + 1)) :
    Measurable fun y : Fin k → ℝ => closeAt s y i := by
  refine Fin.lastCases ?_ (fun i' => ?_) i
  · simp only [closeAt, Fin.lastCases_last]
    exact measurable_const.sub (Finset.measurable_sum univ fun j _ => measurable_pi_apply j)
  · simpa [closeAt] using measurable_pi_apply i'

theorem closeAt_sum {k : ℕ} (s : ℝ) (y : Fin k → ℝ) : (∑ i, closeAt s y i) = s := by
  rw [Fin.sum_univ_castSucc]
  simp [closeAt]

private theorem closeAt_cons {k : ℕ} (s u : ℝ) (y : Fin k → ℝ) :
    closeAt s (Fin.cons u y) = Fin.cons u (closeAt (s - u) y) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change closeAt s (Fin.cons u y) (Fin.last (k + 1)) =
      (Fin.cons u (closeAt (s - u) y) : Fin (k + 2) → ℝ) (Fin.last k).succ
    simp only [closeAt, Fin.lastCases_last, Fin.cons_succ, Fin.sum_univ_succ, Fin.cons_zero]
    ring
  · refine Fin.cases ?_ (fun j => ?_) j
    · change closeAt s (Fin.cons u y) ((0 : Fin (k + 1)).castSucc) =
        (Fin.cons u (closeAt (s - u) y) : Fin (k + 2) → ℝ) 0
      simp only [closeAt, Fin.lastCases_castSucc, Fin.cons_zero]
    · calc _ = y j := by simp only [closeAt, Fin.lastCases_castSucc, Fin.cons_succ]
        _ = _ := by rw [Fin.castSucc_succ]; simp only [closeAt, Fin.cons_succ, Fin.lastCases_castSucc]

def boxKernel {k : ℕ} (B : Fin (k + 1) → ℝ × ℝ) (s : ℝ) (y : Fin k → ℝ) : ℝ :=
  ∏ i, exponentKernel (B i) (closeAt s y i)

theorem boxKernel_integrable {k : ℕ} {a b : ℝ} (ha : 0 < a) {B : Fin (k + 1) → ℝ × ℝ}
    (hB : ∀ i, a ≤ (B i).1 ∧ (B i).1 ≤ (B i).2 ∧ (B i).2 ≤ b) (s : ℝ) :
    Integrable (boxKernel B s) := by
  let I := Set.pi Set.univ (fun _ : Fin k => Set.Icc a b)
  have hI : IsCompact I := isCompact_univ_pi fun _ => isCompact_Icc
  have he : I.indicator (boxKernel B s) = boxKernel B s := by
    funext y
    by_cases h : y ∈ I
    · exact Set.indicator_of_mem h _
    · rw [Set.indicator_of_notMem h]
      symm
      have h' : ∃ j : Fin k, y j ∉ Set.Icc a b := by
        by_contra! hall
        exact h (Set.mem_pi.mpr fun j _ => hall j)
      obtain ⟨j, hj⟩ := h'
      refine prod_eq_zero (mem_univ j.castSucc) ?_
      rw [exponentKernel, Set.indicator_of_notMem]
      intro hmem
      simp only [closeAt, Fin.lastCases_castSucc] at hmem
      exact hj ⟨(hB _).1.trans hmem.1.le, hmem.2.trans (hB _).2.2⟩
  rw [← he, integrable_indicator_iff hI.measurableSet]
  apply Measure.integrableOn_of_bounded (M := (1 / a) ^ (k + 1)) hI.measure_lt_top.ne
  · exact (Finset.measurable_prod _ fun i _ => (exponentKernel_measurable (B i)).comp
      (closeAt_measurable s i)).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro y
    simp only [boxKernel, Real.norm_eq_abs, Finset.abs_prod]
    calc _ ≤ ∏ _i : Fin (k + 1), (1 / a) := prod_le_prod (fun _ _ => abs_nonneg _)
          (fun i _ => exponentKernel_bound ha (hB i).1 _)
      _ = _ := by simp

/-- The recursive coarea kernel equals the Lebesgue integral over the same coordinates
used by `DS5Plan.compositeIntegral`. The last coordinate is eliminated in both formulas. -/
theorem sliceDensity_integral_fin {k : ℕ} {a b : ℝ} (ha : 0 < a) (B : Fin (k + 1) → ℝ × ℝ)
    (hB : ∀ i, a ≤ (B i).1 ∧ (B i).1 ≤ (B i).2 ∧ (B i).2 ≤ b) (s : ℝ) :
    sliceDensity (List.ofFn B) s =
      ∫ y : Fin k → ℝ, ∏ i, exponentKernel (B i) (closeAt s y i) := by
  change _ = ∫ y, boxKernel B s y
  induction k generalizing s with
  | zero =>
    simp only [List.ofFn_succ, List.ofFn_zero, sliceDensity, boxKernel, Fin.prod_univ_castSucc,
      Finset.univ_eq_empty, prod_empty, one_mul, closeAt, Fin.lastCases_last, sum_empty, sub_zero]
    simp [MeasureTheory.volume_pi, Measure.pi_empty_univ, measureReal_def]
  | succ k ih =>
    let E := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm
    have hE : MeasurePreserving E (volume.prod volume) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm
    have he (z : ℝ × (Fin k → ℝ)) : E z = Fin.cons z.1 z.2 := by
      simp [E, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
    have hf : Integrable (fun z : ℝ × (Fin k → ℝ) => boxKernel B s (E z)) (volume.prod volume) :=
      hE.integrable_comp_of_integrable (boxKernel_integrable ha hB s)
    rw [← hE.integral_comp', integral_prod _ hf]
    have hp (u : ℝ) (y : Fin k → ℝ) :
        boxKernel B s (E (u, y)) = exponentKernel (B 0) u * boxKernel (fun i => B i.succ) (s - u) y := by
      rw [he, boxKernel, closeAt_cons, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, boxKernel]
    simp_rw [hp, integral_const_mul, ← ih (fun i => B i.succ) (fun i => hB i.succ)]
    rw [List.ofFn_succ, show List.ofFn (fun i : Fin (k + 1) => B i.succ) =
      B (Fin.succ 0) :: List.ofFn (fun i : Fin k => B i.succ.succ) from List.ofFn_succ, sliceDensity]
    rw [intervalIntegral.integral_of_le (hB 0).2.1, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only [exponentKernel, Set.indicator_apply]
    split_ifs <;> ring

end

end Goldbach.DS5Profile
