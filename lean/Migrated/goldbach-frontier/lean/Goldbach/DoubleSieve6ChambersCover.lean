import Goldbach.DoubleSieve6ChambersRoot
import Mathlib.Analysis.Convex.Measure

/-! Null walls and the volume criterion for covering the sorted slice. -/

namespace Goldbach.DS6.Finite

open Finset Set MeasureTheory DS5Chambers
open scoped Classical ENNReal

noncomputable section

/-- A nonconstant affine hyperplane has zero chart volume. -/
theorem volume_affine_level {n : ℕ} (f : (Fin n → ℝ) →ᵃ[ℝ] ℝ) (b : ℝ)
    (hn : ∃ x y, f x ≠ f y) : volume {x | f x = b} = 0 := by
  let E := (affineSpan ℝ ({b} : Set ℝ)).comap f
  have he : (E : Set (Fin n → ℝ)) = {x | f x = b} := by
    ext x
    simp [E]
  rw [← he]
  apply Measure.addHaar_affineSubspace
  rintro ht
  obtain ⟨x, y, hxy⟩ := hn
  have hx : x ∈ E := by simp [ht]
  have hy : y ∈ E := by simp [ht]
  change x ∈ (E : Set (Fin n → ℝ)) at hx
  change y ∈ (E : Set (Fin n → ℝ)) at hy
  rw [he] at hx hy
  exact hxy (hx.trans hy.symm)

private def wallLinear {n : ℕ} (s : Finset (Fin (n + 1))) : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
  (∑ i : Fin n, if i.castSucc ∈ s then LinearMap.proj i else 0) -
    if Fin.last n ∈ s then ∑ i : Fin n, LinearMap.proj i else 0

private def wallAffine {n : ℕ} (s : Finset (Fin (n + 1))) : (Fin n → ℝ) →ᵃ[ℝ] ℝ where
  toFun x := (if Fin.last n ∈ s then 1 else 0) + wallLinear s x
  linear := wallLinear s
  map_vadd' p v := by simp [vadd_eq_add, map_add]; ring

private theorem wallAffine_apply {n : ℕ} (s : Finset (Fin (n + 1))) (x : Fin n → ℝ) :
    wallAffine s x = ∑ i ∈ s, DS5Plan.closeSlice x i := by
  have he : (univ.filter fun i => i ∈ s) = s := by ext i; simp
  -- Separate the eliminated coordinate from the terms in the chart.
  rw [show (∑ i ∈ s, DS5Plan.closeSlice x i) =
      ∑ i : Fin (n + 1), if i ∈ s then DS5Plan.closeSlice x i else 0 by
        rw [← sum_filter, he]]
  rw [Fin.sum_univ_castSucc]
  change (if Fin.last n ∈ s then (1 : ℝ) else 0) + wallLinear s x = _
  simp only [DS5Plan.closeSlice, Fin.lastCases_last, Fin.lastCases_castSucc, wallLinear, LinearMap.sub_apply,
    LinearMap.sum_apply]
  have h₁ (i : Fin n) : (if i.castSucc ∈ s then LinearMap.proj i else 0 : (Fin n → ℝ) →ₗ[ℝ] ℝ) x =
      if i.castSucc ∈ s then x i else 0 := by split_ifs <;> rfl
  simp only [h₁]
  by_cases h : Fin.last n ∈ s <;> simp [h, LinearMap.sum_apply] <;> ring

/-- A nonempty proper set of the full coordinates defines a null wall even
when its sum includes the eliminated coordinate. -/
theorem volume_groupWall {n : ℕ} (s : Finset (Fin (n + 1))) (hs : s.Nonempty)
    (hne : s ≠ Finset.univ) (c : ℝ) : volume {x | ∑ i ∈ s, DS5Plan.closeSlice x i = c} = 0 := by
  simp_rw [← wallAffine_apply]
  apply volume_affine_level
  obtain ⟨i, hi⟩ := hs
  have hx : ∃ j : Fin (n + 1), j ∉ s := by
    by_contra! h
    exact hne (eq_univ_of_forall h)
  obtain ⟨j, hj⟩ := hx
  let v (p : Fin (n + 1)) (q : Fin (n + 1)) : ℝ := if q = p then 1 else 0
  have hv (p : Fin (n + 1)) : ∑ q, v p q = 1 := by simp [v]
  refine ⟨fun q => v i q.castSucc, fun q => v j q.castSucc, ?_⟩
  rw [wallAffine_apply, wallAffine_apply, closeSlice_recover (hv i), closeSlice_recover (hv j)]
  simp [v, hi, hj]

/-- The grid-open composites form a full-measure subset of the sorted chart. -/
theorem openType_ae {n : ℕ} (hn : 1 ≤ n) {g : Grid} {t : ℚ} (hg : g.Valid t) :
    ∀ᵐ x ∂volume.restrict (sortedSlice t n), g.openType (.composite (n + 1) (DS5Plan.closeSlice x)) := by
  have hG : (0 : ℝ) < g.denominator := by exact_mod_cast hg.denominator_pos
  have hw (s : Finset (Fin (n + 1))) (b : ℕ) (hs : s.Nonempty) (hne : s ≠ Finset.univ) :
      ∀ᵐ x : Fin n → ℝ ∂volume, g.denominator * (∑ i ∈ s, DS5Plan.closeSlice x i) ≠ (b : ℝ) := by
    simp only [ae_iff, not_not]
    have he : {x : Fin n → ℝ | (g.denominator : ℝ) * (∑ i ∈ s, DS5Plan.closeSlice x i) = (b : ℝ)} =
        {x | ∑ i ∈ s, DS5Plan.closeSlice x i = (b : ℝ) / g.denominator} := by
      ext x
      change _ * _ = _ ↔ _ = _ / _
      rw [eq_div_iff hG.ne', mul_comm (g.denominator : ℝ)]
    rw [he]
    exact volume_groupWall s hs hne _
  have hs (i : Fin (n + 1)) (b : ℕ) : ∀ᵐ x : Fin n → ℝ ∂volume,
      g.denominator * DS5Plan.closeSlice x i ≠ (b : ℝ) := by
    have hne : ({i} : Finset (Fin (n + 1))) ≠ Finset.univ := by
      intro he
      have := congrArg Finset.card he
      simp at this
      omega
    simpa only [sum_singleton] using hw {i} b (singleton_nonempty _) hne
  have hp (s : Finset (Fin (n + 1))) (b : ℕ) : ∀ᵐ x : Fin n → ℝ ∂volume,
      s ∈ DS5Plan.properGroups → g.denominator * (∑ i ∈ s, DS5Plan.closeSlice x i) ≠ (b : ℝ) := by
    by_cases h : s ∈ DS5Plan.properGroups
    · have hs' : s.Nonempty ∧ s ≠ Finset.univ := by simpa [DS5Plan.properGroups] using h
      exact (hw s b hs'.1 hs'.2).mono fun _ hx _ => hx
    · exact Filter.Eventually.of_forall fun _ hx => (h hx).elim
  have hcont (i : Fin (n + 1)) : Continuous (fun x : Fin n → ℝ => DS5Plan.closeSlice x i) := by
    refine Fin.lastCases (motive := fun i => Continuous (fun x : Fin n → ℝ => DS5Plan.closeSlice x i)) ?_ (fun j => ?_) i
    · simp only [DS5Plan.closeSlice, Fin.lastCases_last]
      fun_prop
    · simp only [DS5Plan.closeSlice, Fin.lastCases_castSucc]
      fun_prop
  have hmem : MeasurableSet (sortedSlice t n) := by
    apply MeasurableSet.inter
    · change MeasurableSet {x : Fin n → ℝ | Monotone (DS5Plan.closeSlice x)}
      have he : {x : Fin n → ℝ | Monotone (DS5Plan.closeSlice x)} =
          ⋂ i : Fin (n + 1), ⋂ j : Fin (n + 1), {x | i ≤ j → DS5Plan.closeSlice x i ≤ DS5Plan.closeSlice x j} := by
        ext; simp [Monotone]
      rw [he]
      apply MeasurableSet.iInter
      intro i
      apply MeasurableSet.iInter
      intro j
      by_cases h : i ≤ j
      · simpa only [h, true_implies] using measurableSet_le (hcont i).measurable (hcont j).measurable
      · simp [h]
    · change MeasurableSet {x : Fin n → ℝ | ∀ i, (t : ℝ) ≤ DS5Plan.closeSlice x i}
      have he : {x : Fin n → ℝ | ∀ i, (t : ℝ) ≤ DS5Plan.closeSlice x i} =
          ⋂ i : Fin (n + 1), {x | (t : ℝ) ≤ DS5Plan.closeSlice x i} := by ext; simp
      rw [he]
      exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (hcont i).measurable
  have hbad₁ := ae_all_iff.mpr fun i => ae_all_iff.mpr (hs i)
  have hbad₂ := ae_all_iff.mpr fun s => ae_all_iff.mpr (hp s)
  rw [ae_restrict_iff' hmem]
  filter_upwards [hbad₁, hbad₂] with x hx hxx hxs
  have he : ∑ i, DS5Plan.closeSlice x i = 1 := by rw [Fin.sum_univ_castSucc]; simp [DS5Plan.closeSlice]
  exact ⟨by omega, hxs.1, he, fun i => hg.exponent_eq ▸ hxs.2 i, fun i b _ => hx i b,
    fun s hs b _ => hxx s b hs⟩

/-- A closed chart simplex is compact regardless of degeneracy. -/
theorem compact_simplexHull {n : ℕ} (v : Fin (n + 1) → Fin n → ℝ) : IsCompact (simplexHull v) := by
  rw [simplexHull_affine v (Fin.last n)]
  exact (isCompact_positiveSimplex n 1).image
    (((vertexMatrix v (Fin.last n)).toLin').continuous_on_pi.add continuous_const)

/-- A convex closed domain is covered by a compact subset of the same
positive volume. Equality of volumes first gives an almost-everywhere cover.
The interior and its closure give the pointwise cover. -/
theorem cover_of_volume {n : ℕ} {s u : Set (Fin n → ℝ)} (hs : IsCompact s) (hc : Convex ℝ s)
    (hu : IsCompact u) (hsub : u ⊆ s) (hpos : 0 < volume s)
    (he : volume.real u = volume.real s) : u = s := by
  have hvol : volume u = volume s := (ENNReal.toReal_eq_toReal_iff' hu.measure_ne_top hs.measure_ne_top).mp he
  have hdiff : volume (s \ u) = 0 := by
    rw [measure_sdiff hsub hu.isClosed.measurableSet.nullMeasurableSet hu.measure_ne_top, hvol, tsub_self]
  have hsub' : interior s ⊆ u := by
    have ho : IsOpen (interior s \ u) := isOpen_interior.sdiff hu.isClosed
    have hz := measure_mono_null (sdiff_subset_sdiff_left interior_subset : interior s \ u ⊆ s \ u) hdiff
    have hzero := ho.eq_empty_of_measure_zero hz
    exact sdiff_eq_empty.mp hzero
  have hne : (interior s).Nonempty := by
    by_contra! hn
    have hz := hc.addHaar_frontier volume
    rw [frontier, hn, Set.sdiff_empty, hs.isClosed.closure_eq] at hz
    exact hpos.ne' hz
  have hfull : closure (interior s) = s := by
    rw [hc.closure_interior_eq_closure_of_nonempty_interior hne, hs.isClosed.closure_eq]
  exact subset_antisymm hsub (hfull ▸ closure_minimal hsub' hu.isClosed)

end
end Goldbach.DS6.Finite
