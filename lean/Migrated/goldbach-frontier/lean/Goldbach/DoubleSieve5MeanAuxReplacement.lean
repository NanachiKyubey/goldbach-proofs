import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Pi

/-! Uniform coordinate replacement in the ordered prime-product means. -/

namespace Goldbach.DS5Mean

open Finset MeasureTheory
open scoped Classical

noncomputable section

/-- The discrete and continuous prime measures may be compared on any interval,
including empty intervals, half-open intervals and singletons. -/
def IntervalDiscrepancy (μ ν : Measure ℝ) (ε : ℝ) : Prop :=
  ∀ S : Set ℝ, MeasurableSet S → Set.OrdConnected S → |μ.real S - ν.real S| ≤ ε

private theorem integrable_finite_bounded {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Integrable f μ := by
  apply integrableOn_univ.mp
  exact Measure.integrableOn_of_bounded (measure_ne_top _ _) hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hC x)

private theorem integral_via_interval_tails (μ : Measure ℝ) [IsFiniteMeasure μ] {S : Set ℝ}
    (hS : MeasurableSet S) {f : ℝ → ℝ} (hf : Measurable f) {B : ℝ}
    (hcap : ∀ x ∈ S, 0 ≤ f x ∧ f x ≤ B) :
    (∫ x in S, f x ∂μ) = ∫ t in Set.Ioc 0 B, μ.real (S ∩ {x | t < f x}) := by
  have hInt : IntegrableOn f S μ := Measure.integrableOn_of_bounded (measure_ne_top _ _) hf.aestronglyMeasurable
    ((ae_restrict_iff' hS).mpr (.of_forall fun x hx => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hcap x hx).1]
      exact (hcap x hx).2))
  have h0 : 0 ≤ᵐ[μ.restrict S] f := (ae_restrict_iff' hS).mpr (.of_forall fun x hx => (hcap x hx).1)
  rw [hInt.integral_eq_integral_meas_lt h0]
  have he (t : ℝ) : (μ.restrict S).real {x | t < f x} = μ.real (S ∩ {x | t < f x}) := by
    rw [measureReal_def, Measure.restrict_apply (measurableSet_lt measurable_const hf), Set.inter_comm]
    rfl
  simp_rw [he]
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (.of_forall fun t => ?_)
  by_cases ht : 0 < t
  · rw [Set.indicator_of_mem (show t ∈ Set.Ioi 0 from ht)]
    by_cases ht' : t ≤ B
    · rw [Set.indicator_of_mem (show t ∈ Set.Ioc 0 B from ⟨ht, ht'⟩)]
    · rw [Set.indicator_of_notMem (show t ∉ Set.Ioc 0 B from fun h => ht' h.2)]
      have hem : S ∩ {x | t < f x} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x h =>
        ht' ((h.2.trans_le (hcap x h.1).2).le)
      simp [hem]
  · rw [Set.indicator_of_notMem (show t ∉ Set.Ioi 0 from ht),
      Set.indicator_of_notMem (show t ∉ Set.Ioc 0 B from fun h => ht h.1)]

private theorem tail_measure_bounded (μ : Measure ℝ) [IsFiniteMeasure μ]
    (S : Set ℝ) (f : ℝ → ℝ) (B : ℝ) :
    IntegrableOn (fun t => μ.real (S ∩ {x | t < f x})) (Set.Ioc 0 B) := by
  have hanti : Antitone (fun t => μ.real (S ∩ {x | t < f x})) := by
    intro t u htu
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun x hx => ⟨hx.1, htu.trans_lt hx.2⟩)
  apply Measure.integrableOn_of_bounded (M := μ.real Set.univ) (by simp) hanti.measurable.aestronglyMeasurable
  exact .of_forall fun t => by
    rw [Real.norm_eq_abs, measureReal_def, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))

/-- A nonnegative monotone multiplier on a single interval costs its supremum.
This is the measure version of the one-coordinate Abel estimate. -/
theorem monotone_interval_replacement {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {ε : ℝ} (hdis : IntervalDiscrepancy μ ν ε)
    {S : Set ℝ} (hS : MeasurableSet S) (hord : Set.OrdConnected S) {f : ℝ → ℝ}
    (hf : Measurable f) (hmono : MonotoneOn f S) {B : ℝ} (hB : 0 ≤ B)
    (hcap : ∀ x ∈ S, 0 ≤ f x ∧ f x ≤ B) :
    |(∫ x in S, f x ∂μ) - ∫ x in S, f x ∂ν| ≤ B * ε := by
  rw [integral_via_interval_tails μ hS hf hcap, integral_via_interval_tails ν hS hf hcap,
    ← integral_sub (tail_measure_bounded μ S f B) (tail_measure_bounded ν S f B)]
  have hpt (t : ℝ) (_ : t ∈ Set.Ioc 0 B) : ‖μ.real (S ∩ {x | t < f x}) -
      ν.real (S ∩ {x | t < f x})‖ ≤ ε := by
    rw [Real.norm_eq_abs]
    apply hdis _ (hS.inter (measurableSet_lt measurable_const hf))
    rw [Set.ordConnected_def]
    intro x hx y hy v hv
    have hvS := (Set.ordConnected_def.mp hord hx.1 hy.1) hv
    exact ⟨hvS, hx.2.trans_le (hmono hx.1 hvS hv.1)⟩
  have hv : volume (Set.Ioc (0 : ℝ) B) < ⊤ := by simp [Real.volume_Ioc]
  have h := norm_setIntegral_le_of_norm_le_const hv hpt
  simpa only [Real.norm_eq_abs, measureReal_def, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal hB, mul_comm ε] using h

private theorem pi_fin_mass {k : ℕ} (μ : Measure ℝ) [IsFiniteMeasure μ] :
    (Measure.pi (fun _ : Fin k => μ)).real Set.univ = (μ.real Set.univ) ^ k := by
  rw [measureReal_def, Measure.pi_univ, prod_const, card_univ, Fintype.card_fin, ENNReal.toReal_pow]
  rfl

/-- The one-coordinate comparison is sufficient in a product of any fixed degree.
The bound uses one replacement for every coordinate and the total masses of the other factors. -/
theorem product_replacement {k : ℕ} {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {M E B : ℝ} (hM : 1 ≤ M) (hμ : μ.real Set.univ ≤ M) (hν : ν.real Set.univ ≤ M)
    (hE : 0 ≤ E) {F : (Fin k → ℝ) → ℝ} (hF : Measurable F) (hB : ∀ x, |F x| ≤ B)
    (hcoord : ∀ (i : Fin k) (x : Fin k → ℝ),
      |(∫ u, F (Function.update x i u) ∂μ) - ∫ u, F (Function.update x i u) ∂ν| ≤ E) :
    |(∫ x, F x ∂Measure.pi (fun _ : Fin k => μ)) - ∫ x, F x ∂Measure.pi (fun _ : Fin k => ν)| ≤
      (k : ℝ) * M ^ k * E := by
  induction k with
  | zero =>
    have he : Measure.pi (fun _ : Fin 0 => μ) = Measure.pi (fun _ : Fin 0 => ν) := by
      congr 1
      funext i
      exact Fin.elim0 i
    rw [he]
    simp
  | succ k ih =>
    let μ' := Measure.pi (fun _ : Fin k => μ)
    let ν' := Measure.pi (fun _ : Fin k => ν)
    let A := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm
    have he (y : ℝ × (Fin k → ℝ)) : A y = Fin.cons y.1 y.2 := by
      simp [A, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
    let G (p : ℝ × (Fin k → ℝ)) := F (A p)
    have hg : Measurable G := hF.comp A.measurable
    have hμe : MeasurePreserving A (μ.prod μ') (Measure.pi (fun _ : Fin (k + 1) => μ)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => μ) 0).symm
    have hνe : MeasurePreserving A (ν.prod ν') (Measure.pi (fun _ : Fin (k + 1) => ν)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => ν) 0).symm
    have hGμ : Integrable G (μ.prod μ') := integrable_finite_bounded _ hg fun p => hB (A p)
    have hGν : Integrable G (ν.prod ν') := integrable_finite_bounded _ hg fun p => hB (A p)
    have hGμν : Integrable G (μ.prod ν') := integrable_finite_bounded _ hg fun p => hB (A p)
    rw [← hμe.integral_comp', ← hνe.integral_comp']
    change |(∫ p, G p ∂μ.prod μ') - ∫ p, G p ∂ν.prod ν'| ≤ _
    have h₁ : |(∫ p, G p ∂μ.prod μ') - ∫ p, G p ∂μ.prod ν'| ≤ ((k : ℝ) * M ^ k * E) * M := by
      rw [integral_prod _ hGμ, integral_prod _ hGμν,
        ← integral_sub hGμ.integral_prod_left hGμν.integral_prod_left]
      have hb (u : ℝ) : |(∫ p, G (u, p) ∂μ') - ∫ p, G (u, p) ∂ν'| ≤ (k : ℝ) * M ^ k * E := by
        simp_rw [G, he]
        apply ih (F := fun p => F (Fin.cons u p))
        · have hm : Measurable fun p : Fin k → ℝ => G (u, p) := hg.comp (measurable_const.prodMk measurable_id)
          simpa only [G, he] using hm
        · exact fun p => hB (Fin.cons u p)
        · intro i p
          simp_rw [Fin.cons_update]
          exact hcoord i.succ (Fin.cons u p)
      have h := norm_integral_le_of_norm_le_const (μ := μ)
        (f := fun u => (∫ p, G (u, p) ∂μ') - ∫ p, G (u, p) ∂ν') (Filter.Eventually.of_forall
        (fun u => by simpa only [Real.norm_eq_abs] using hb u))
      calc _ ≤ ((k : ℝ) * M ^ k * E) * μ.real Set.univ := by
            simpa only [Real.norm_eq_abs] using h
        _ ≤ _ := mul_le_mul_of_nonneg_left hμ (by positivity)
    have h₂ : |(∫ p, G p ∂μ.prod ν') - ∫ p, G p ∂ν.prod ν'| ≤ E * M ^ k := by
      rw [integral_prod_symm _ hGμν, integral_prod_symm _ hGν,
        ← integral_sub hGμν.integral_prod_right hGν.integral_prod_right]
      have hb (y : Fin k → ℝ) : |(∫ u, G (u, y) ∂μ) - ∫ u, G (u, y) ∂ν| ≤ E := by
        have h := hcoord 0 (Fin.cons 0 y)
        simpa only [G, he, Fin.update_cons_zero] using h
      have hh := norm_integral_le_of_norm_le_const (μ := ν')
        (f := fun y => (∫ u, G (u, y) ∂μ) - ∫ u, G (u, y) ∂ν) (Filter.Eventually.of_forall
        (fun y => by simpa only [Real.norm_eq_abs] using hb y))
      have hν' : ν'.real Set.univ ≤ M ^ k := by
        rw [pi_fin_mass]
        exact pow_le_pow_left₀ ENNReal.toReal_nonneg hν _
      calc _ ≤ E * ν'.real Set.univ := by simpa only [Real.norm_eq_abs] using hh
        _ ≤ _ := mul_le_mul_of_nonneg_left hν' hE
    calc _ ≤ |(∫ p, G p ∂μ.prod μ') - ∫ p, G p ∂μ.prod ν'| +
          |(∫ p, G p ∂μ.prod ν') - ∫ p, G p ∂ν.prod ν'| := abs_sub_le _ _ _
      _ ≤ ((k : ℝ) * M ^ k * E) * M + E * M ^ k := add_le_add h₁ h₂
      _ ≤ _ := by
        have hpow : M ^ k ≤ M ^ (k + 1) := pow_le_pow_right₀ hM (Nat.le_succ _)
        have hex := mul_le_mul_of_nonneg_left hpow hE
        push_cast
        rw [pow_succ M k] at hex ⊢
        nlinarith only [hex]

end

end Goldbach.DS5Mean
