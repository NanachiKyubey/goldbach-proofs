import Goldbach.DoubleSieve5MeanAuxContinuous
import Goldbach.DoubleSieve5MeanAuxExponentFibre
import Goldbach.DoubleSieve5MeanAuxPrimeMeasure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Exact continuous and atomic product measures for the signed score windows. -/

namespace Goldbach.DS5Mean

open Finset MeasureTheory
open SieveRange2Mean (primeExponent)
open scoped Classical ENNReal

noncomputable section

private theorem lintegral_pi_product {k : ℕ} (w : Fin k → ℝ → ℝ≥0∞) (hw : ∀ i, Measurable (w i)) :
    (∫⁻ y : Fin k → ℝ, ∏ i, w i (y i)) = ∏ i, ∫⁻ u : ℝ, w i u := by
  induction k with
  | zero => simp [volume_pi]
  | succ k ih =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm
    have he (p : ℝ × (Fin k → ℝ)) : e p = Fin.cons p.1 p.2 := by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
    have hpres : MeasurePreserving e (volume.prod volume) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm
    rw [← hpres.lintegral_comp_emb e.measurableEmbedding]
    have hpt (p : ℝ × (Fin k → ℝ)) : (∏ i, w i (e p i)) = w 0 p.1 * ∏ i, w i.succ (p.2 i) := by
      rw [he, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
    simp_rw [hpt]
    have hg : Measurable (fun y : Fin k → ℝ => ∏ i, w i.succ (y i)) :=
      Finset.measurable_prod univ fun i _ => (hw i.succ).comp (measurable_pi_apply i)
    rw [lintegral_prod_mul (hw 0).aemeasurable hg.aemeasurable,
      ih (fun i => w i.succ) (fun i => hw i.succ), Fin.prod_univ_succ]

private theorem pi_withDensity {k : ℕ} (w : Fin k → ℝ → ℝ≥0∞) (hw : ∀ i, Measurable (w i))
    [∀ i, SigmaFinite ((volume : Measure ℝ).withDensity (w i))] :
    Measure.pi (fun i => (volume : Measure ℝ).withDensity (w i)) =
      (volume : Measure (Fin k → ℝ)).withDensity (fun y => ∏ i, w i (y i)) := by
  apply Measure.pi_eq
  intro s hs
  have hrect : MeasurableSet (Set.univ.pi s) := MeasurableSet.pi Set.countable_univ fun i _ => hs i
  rw [withDensity_apply _ hrect, ← lintegral_indicator hrect]
  have he (y : Fin k → ℝ) :
      (Set.univ.pi s).indicator (fun x : Fin k → ℝ => ∏ i, w i (x i)) y = ∏ i, (s i).indicator (w i) (y i) := by
    by_cases hy : y ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hy]
      exact prod_congr rfl fun i _ => (Set.indicator_of_mem (hy i (Set.mem_univ i)) _).symm
    · rw [Set.indicator_of_notMem hy]
      obtain ⟨i, hi⟩ : ∃ i, y i ∉ s i := by
        simpa only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] using hy
      exact (prod_eq_zero (mem_univ i) (Set.indicator_of_notMem hi _)).symm
  simp_rw [he, withDensity_apply _ (hs _), ← lintegral_indicator (hs _)]
  exact lintegral_pi_product (fun i => (s i).indicator (w i)) (fun i => (hw i).indicator (hs i))

/-- The continuous reciprocal-prime product gives the same integral as exponent
coarea on the full window. The upper one-coordinate cutoff is automatic on that window. -/
theorem density_window_integral {k : ℕ} {z a b h : ℝ} (hz : 0 < z) (hb : b ≤ h)
    (F : (Fin (k + 1) → ℝ) → ℝ) (W : ℝ → ℝ) :
    (∫ y, windowIntegrand z a b F W y ∂Measure.pi (fun _ : Fin (k + 1) => reciprocalDensity z h)) =
      signedExponentMass z a b F W := by
  let w : ℝ → ℝ≥0∞ := (Set.Icc z h).indicator fun u => ENNReal.ofReal u⁻¹
  have hw : Measurable w := measurable_id.inv.ennreal_ofReal.indicator measurableSet_Icc
  have hν : reciprocalDensity z h = (volume : Measure ℝ).withDensity w := by
    unfold reciprocalDensity w
    rw [withDensity_indicator measurableSet_Icc]
  have hfin := reciprocalDensity_finite (h := h) hz
  have hfin' : IsFiniteMeasure ((volume : Measure ℝ).withDensity w) := hν ▸ hfin
  rw [hν, pi_withDensity (fun _ => w) (fun _ => hw)]
  have hm : Measurable (fun y : Fin (k + 1) → ℝ => ∏ i, w (y i)) :=
    Finset.measurable_prod _ fun i _ => hw.comp (measurable_pi_apply i)
  have htop : ∀ᵐ y : Fin (k + 1) → ℝ, (∏ i, w (y i)) < ⊤ := .of_forall fun y => by
    apply lt_top_iff_ne_top.mpr (ENNReal.prod_ne_top (fun i _ => ?_))
    by_cases hy : y i ∈ Set.Icc z h <;> simp [w, hy]
  rw [integral_withDensity_eq_integral_toReal_smul hm htop]
  let D : Set (Fin (k + 1) → ℝ) := {y | (∀ i, z ≤ y i) ∧ (∑ i, y i) ∈ Set.Ioc a b}
  have hD : MeasurableSet D := by
    rw [show D = (⋂ i : Fin (k + 1), {y : Fin (k + 1) → ℝ | z ≤ y i}) ∩
      (fun y : Fin (k + 1) → ℝ => ∑ i, y i) ⁻¹' Set.Ioc a b by ext y; simp [D]]
    exact (MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)).inter
      (measurableSet_Ioc.preimage (Finset.measurable_sum _ fun i _ => measurable_pi_apply i))
  change _ = ∫ y in D, W (∑ i, y i) * F (fun i => y i / ∑ j, y j) / ∏ i, y i
  rw [← integral_indicator hD]
  apply integral_congr_ae
  refine .of_forall fun y => ?_
  change (∏ i, w (y i)).toReal • windowIntegrand z a b F W y = _
  by_cases hy : y ∈ D
  · rw [Set.indicator_of_mem hy]
    have hpt (i : Fin (k + 1)) : y i ∈ Set.Icc z h :=
      ⟨hy.1 i, (single_le_sum (fun j _ => hz.le.trans (hy.1 j)) (mem_univ i)).trans (hy.2.2.trans hb)⟩
    have hw' (i : Fin (k + 1)) : (w (y i)).toReal = (y i)⁻¹ := by
      dsimp only [w]
      rw [Set.indicator_of_mem (hpt i), ENNReal.toReal_ofReal (inv_nonneg.mpr (hz.le.trans (hy.1 i)))]
    unfold windowIntegrand
    rw [if_pos (show (∀ i, z ≤ y i) ∧ (∑ i, y i) ∈ Set.Ioc a b from hy),
      smul_eq_mul, ENNReal.toReal_prod, prod_congr rfl (fun i _ => hw' i), prod_inv_distrib, div_eq_mul_inv, mul_comm]
    rfl
  · rw [Set.indicator_of_notMem hy]
    unfold windowIntegrand
    rw [if_neg (show ¬ ((∀ i, z ≤ y i) ∧ (∑ i, y i) ∈ Set.Ioc a b) from hy), smul_zero]

private def primeTupleCoeff {k X Z : ℕ} (p : Fin k → roughPrimes X Z) : ℝ≥0∞ :=
  ∏ i, ENNReal.ofReal (((p i).val : ℝ)⁻¹)

private def primeTupleExponents {k X Z : ℕ} (p : Fin k → roughPrimes X Z) : Fin k → ℝ :=
  fun i => primeExponent X (p i).val

private theorem pi_prime_atoms (k X Z : ℕ) :
    Measure.pi (fun _ : Fin k => reciprocalPrimeMeasure X Z) =
      ∑ p : Fin k → roughPrimes X Z, primeTupleCoeff p • Measure.dirac (primeTupleExponents p) := by
  apply Measure.pi_eq
  intro s hs
  have hrect : MeasurableSet (Set.univ.pi s) := MeasurableSet.pi Set.countable_univ fun i _ => hs i
  have hsingle (i : Fin k) : reciprocalPrimeMeasure X Z (s i) =
      ∑ q : roughPrimes X Z, ENNReal.ofReal ((q.val : ℝ)⁻¹) * (s i).indicator 1 (primeExponent X q.val) := by
    simp only [reciprocalPrimeMeasure, Measure.finsetSum_apply, Measure.smul_apply, Measure.dirac_apply' _ (hs i), smul_eq_mul]
    exact (sum_attach (roughPrimes X Z) (fun q => ENNReal.ofReal ((q : ℝ)⁻¹) * (s i).indicator 1 (primeExponent X q))).symm
  simp_rw [hsingle, Fintype.prod_sum]
  rw [Measure.finsetSum_apply]
  refine sum_congr rfl fun p _ => ?_
  rw [Measure.smul_apply, Measure.dirac_apply' _ hrect, smul_eq_mul, primeTupleCoeff]
  have he : (Set.univ.pi s).indicator (1 : (Fin k → ℝ) → ℝ≥0∞) (primeTupleExponents p) =
      ∏ i, (s i).indicator (1 : ℝ → ℝ≥0∞) (primeExponent X (p i).val) := by
    by_cases hp : primeTupleExponents p ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hp]
      have hi (i : Fin k) : primeExponent X (p i).val ∈ s i := hp i (Set.mem_univ _)
      simp only [Set.indicator_of_mem (hi _), Pi.one_apply, prod_const_one]
    · rw [Set.indicator_of_notMem hp]
      obtain ⟨i, hi⟩ : ∃ i, primeExponent X (p i).val ∉ s i := by
        simpa only [Set.mem_pi, Set.mem_univ, true_implies, primeTupleExponents, not_forall] using hp
      exact (prod_eq_zero (mem_univ i) (Set.indicator_of_notMem hi _)).symm
  rw [he, ← prod_mul_distrib]

/-- The discrete reciprocal-prime product expands as the full ordered sum. -/
theorem prime_product_integral (k X Z : ℕ) (F : (Fin k → ℝ) → ℝ) :
    (∫ y, F y ∂Measure.pi (fun _ : Fin k => reciprocalPrimeMeasure X Z)) =
      ∑ p : Fin k → roughPrimes X Z,
        (∏ i, (((p i).val : ℝ)⁻¹)) * F (fun i => primeExponent X (p i).val) := by
  rw [pi_prime_atoms, integral_finsetSum_measure]
  · simp only [integral_smul_measure, integral_dirac, smul_eq_mul, primeTupleCoeff, ENNReal.toReal_prod,
      ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg _))]
    rfl
  · intro p _
    apply Integrable.smul_measure (integrable_dirac (by simp))
    exact ENNReal.prod_ne_top (fun _ _ => ENNReal.ofReal_ne_top)

end

end Goldbach.DS5Mean
