import GBLinnikMajorAnalyticWindowBounded
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

open MeasureTheory Finset Set
namespace GBLinnikMajorAnalyticWeightedCount

noncomputable def count {ι : Type*} (s : Finset ι) (height w : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ s, if height i ≤ t then w i else 0

/-- Layer-cake identity with explicit indexed weights to retain analytic multiplicity. -/
theorem sum_tail_eq {ι : Type*} (s : Finset ι) (height w : ι → ℝ)
    (G : ℝ → ℝ) (hheight : ∀ i ∈ s, 0 ≤ height i)
    (hG : IntegrableOn G (Set.Ici 0)) :
    (∑ i ∈ s, w i * ∫ t in Set.Ici (height i), G t) =
      ∫ t in Set.Ici 0, count s height w t * G t := by
  unfold count
  simp_rw [Finset.sum_mul]
  have h (i : ι) (t : ℝ) :
      (if height i ≤ t then w i else 0) * G t =
        (Set.Ici (height i)).indicator (fun t => w i * G t) t := by
    by_cases hi : height i ≤ t
    · simp [hi]
    · simp [hi]
  simp_rw [h]
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro i hi
    rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
    have hs : Set.Ici (height i) ∩ Set.Ici 0 = Set.Ici (height i) :=
      Set.inter_eq_left.mpr (Set.Ici_subset_Ici.mpr (hheight i hi))
    rw [hs,integral_const_mul]
  · intro i hi
    apply IntegrableOn.integrable_indicator _ measurableSet_Ici
    have hh : IntegrableOn (fun t => w i * G t) (Set.Ici 0) := hG.const_mul _
    change Integrable _ ((volume.restrict (Set.Ici 0)).restrict (Set.Ici (height i)))
    rw [Measure.restrict_restrict measurableSet_Ici,
      Set.inter_eq_left.mpr (Set.Ici_subset_Ici.mpr (hheight i hi))]
    exact hh.mono_set (Set.Ici_subset_Ici.mpr (hheight i hi))

/-- The first exponentially weighted zero moment is an integral of the count. -/
theorem weighted_exp_eq {ι : Type*} (s : Finset ι) (height w : ι → ℝ)
    {l : ℝ} (hl : 0 < l) (hheight : ∀ i ∈ s, 0 ≤ height i) :
    (∑ i ∈ s, w i * Real.exp (-l*height i)) =
      ∫ t in Set.Ici 0, count s height w t * (l*Real.exp (-l*t)) := by
  have hG : IntegrableOn (fun t : ℝ => l*Real.exp (-l*t)) (Set.Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos hl) 0).const_mul l
  rw [← sum_tail_eq s height w _ hheight hG]
  apply sum_congr rfl
  intro i _
  congr 1
  rw [integral_Ici_eq_integral_Ioi, integral_const_mul,
    integral_exp_mul_Ioi (neg_neg_of_pos hl)]
  field_simp

private theorem integrable_poly_exp (m : ℕ) {l : ℝ} (hl : 0 < l) :
    IntegrableOn (fun t : ℝ => t^m * Real.exp (-l*t)) (Ici 0) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  simpa only [Real.rpow_natCast,Real.rpow_one] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow (s:=(m:ℝ)) (p:=1)
      (by linarith [Nat.cast_nonneg (α:=ℝ) m]) (by norm_num) hl)

theorem integral_exp2 {l h : ℝ} (hl : 0 < l) (hh : 0 ≤ h) :
    (∫ t in Ici h, (l*t^2-2*t)*Real.exp (-l*t)) = h^2*Real.exp (-l*h) := by
  let G (t : ℝ) := -(t^2*Real.exp (-l*t))
  let g (t : ℝ) := (l*t^2-2*t)*Real.exp (-l*t)
  have hD (t : ℝ) : HasDerivAt G (g t) t := by
    have he := ((hasDerivAt_id t).const_mul (-l)).exp
    have hP := (hasDerivAt_id t).pow 2
    have hh := (hP.mul he).neg
    convert hh using 1
    · rfl
    unfold g
    simp
    ring
  have hInt : IntegrableOn g (Ici 0) := by
    have h2 := integrable_poly_exp 2 hl
    have h1 := integrable_poly_exp 1 hl
    have hV : IntegrableOn (fun t => l*(t^2*Real.exp (-l*t)) -
         2*(t^1*Real.exp (-l*t))) (Ici 0) := (h2.const_mul _).sub (h1.const_mul _)
    convert hV using 1
    funext t
    unfold g
    ring
  have hLim : Filter.Tendsto G Filter.atTop (nhds 0) := by
    simpa only [G,Real.rpow_two,neg_zero] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 l hl).neg
  rw [integral_Ici_eq_integral_Ioi]
  change (∫ t in Ioi h, g t) = _
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hD t)
    (hInt.mono_set (fun t ht => hh.trans ((Set.mem_Ioi.mp ht).le))) hLim]
  simp [G]

/-- The second exponentially weighted moment. The signed kernel is exact, so
any later inequality should keep or explicitly account for its negative portion. -/
theorem weighted_exp2_eq {ι : Type*} (s : Finset ι) (height w : ι → ℝ)
    {l : ℝ} (hl : 0 < l) (hheight : ∀ i ∈ s, 0 ≤ height i) :
    (∑ i ∈ s, w i * (height i)^2 * Real.exp (-l*height i)) =
      ∫ t in Set.Ici 0, count s height w t * ((l*t^2-2*t)*Real.exp (-l*t)) := by
  have hG : IntegrableOn (fun t => (l*t^2-2*t)*Real.exp (-l*t)) (Set.Ici 0) := by
    have h2 := integrable_poly_exp 2 hl
    have h1 := integrable_poly_exp 1 hl
    have hV : IntegrableOn (fun t => l*(t^2*Real.exp (-l*t)) -
         2*(t^1*Real.exp (-l*t))) (Ici 0) := (h2.const_mul _).sub (h1.const_mul _)
    convert hV using 1
    funext t
    ring
  rw [← sum_tail_eq s height w _ hheight hG]
  apply sum_congr rfl
  intro i hi
  rw [integral_exp2 hl (hheight i hi)]
  ring

end GBLinnikMajorAnalyticWeightedCount
#print axioms GBLinnikMajorAnalyticWeightedCount.weighted_exp_eq

#print axioms GBLinnikMajorAnalyticWeightedCount.weighted_exp2_eq
