import Goldbach.DoubleSieve6ChambersCover

/-! Assemble checked simplex hulls in each degree. -/

namespace Goldbach.DS6.Finite

open Finset Set MeasureTheory DS5Chambers
open scoped Classical ENNReal Function

noncomputable section

private theorem convex_hull {n : ℕ} (v : Fin (n + 1) → Fin n → ℝ) :
    Convex ℝ (simplexHull v) := by
  rintro x ⟨w, hw, hws, hx⟩ y ⟨z, hz, hzs, hy⟩ a b ha hb hab
  refine ⟨fun j => a * w j + b * z j, fun j => add_nonneg (mul_nonneg ha (hw j)) (mul_nonneg hb (hz j)), ?_, ?_⟩
  · rw [sum_add_distrib, ← mul_sum, ← mul_sum, hws, hzs, mul_one, mul_one]
    exact hab
  · intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx i, hy i, add_mul,
      sum_add_distrib, mul_assoc, ← mul_sum]

/-- The parameter range in the certificate yields a positive root simplex. -/
theorem sortedSlice_compact_convex {n : ℕ} (t : ℚ) (ht : ((n + 1 : ℕ) : ℝ) * (t : ℝ) < 1) :
    IsCompact (sortedSlice t n) ∧ Convex ℝ (sortedSlice t n) := by
  rw [sortedSlice_eq_root t ht]
  exact ⟨compact_simplexHull _, convex_hull _⟩

/-- One differing open-wall comparison certifies that two hulls meet only
on a set of measure zero. -/
theorem different_chambers_aedisjoint {ι : Type} {n : ℕ} {g : Grid} {t : ℚ}
    (hg : g.Valid t) (hn : 1 ≤ n) (T : ι → Simplex n) (p : ι → Point (n + 1))
    (hT : ∀ i, (T i).chamberCheck (p i) g = true)
    {i j : ι} (hDifferent : ∀ u, Comparisons g (p i).below u → Comparisons g (p j).below u → False) :
    AEDisjoint volume ((T i).hull g) ((T j).hull g) := by
  have hi : (T i).hull g ⊆ sortedSlice t n := Simplex.hull_subset_sorted hg (fun l => by
    have hc := List.all_eq_true.mp (hT i) l (List.mem_finRange _)
    simp only [Bool.and_eq_true] at hc
    exact hc.1)
  have hbad := (openType_ae hn hg).filter_mono (ae_mono (Measure.restrict_mono
    (show (T i).hull g ∩ (T j).hull g ⊆ sortedSlice t n from inter_subset_left.trans hi) le_rfl))
  have ha : MeasurableSet ((T i).hull g ∩ (T j).hull g) :=
    (compact_simplexHull ((T i).free g)).isClosed.measurableSet.inter
      (compact_simplexHull ((T j).free g)).isClosed.measurableSet
  rw [ae_restrict_iff' ha] at hbad
  have hzero : ∀ᵐ u ∂(volume : Measure (Fin n → ℝ)), u ∉ (T i).hull g ∩ (T j).hull g := by
    filter_upwards [hbad] with u hu hmem
    exact hDifferent (u := DS5Plan.closeSlice u)
      (Simplex.chamberCheck_sound hg (hT i) hmem.1 (hu hmem))
      (Simplex.chamberCheck_sound hg (hT j) hmem.2 (hu hmem))
  change volume ((T i).hull g ∩ (T j).hull g) = 0
  have hh := ae_iff.mp hzero
  simpa only [Classical.not_not, Set.setOf_mem_eq] using hh

/-- Volumes of finitely many almost-disjoint compact cells add in the real
volume units used by the rational determinant checks. -/
theorem volume_iUnion_of_cells {ι : Type} [Fintype ι] {n : ℕ} (E : ι → Set (Fin n → ℝ))
    (hc : ∀ i, IsCompact (E i)) (hdisj : Pairwise (AEDisjoint volume on E)) :
    volume.real (⋃ i, E i) = ∑ i, volume.real (E i) := by
  rw [measureReal_def, measure_iUnion₀ hdisj (fun i => (hc i).isClosed.measurableSet.nullMeasurableSet), tsum_fintype,
    ENNReal.toReal_sum (fun i _ => (hc i).measure_ne_top)]
  rfl

/-- Containment, null overlaps and exact volume exhaust the sorted slice,
including all of its boundary faces. -/
theorem simplex_partition {ι : Type} [Fintype ι] {n : ℕ} {g : Grid} {t : ℚ}
    (ht : ((n + 1 : ℕ) : ℝ) * (t : ℝ) < 1) (T : ι → Simplex n)
    (hsub : ∀ i, (T i).hull g ⊆ sortedSlice t n)
    (hdisj : Pairwise (AEDisjoint volume on (fun i => (T i).hull g)))
    (hpos : 0 < volume (sortedSlice t n))
    (hv : (∑ i, volume.real ((T i).hull g)) = volume.real (sortedSlice t n)) :
    (⋃ i, (T i).hull g) = sortedSlice t n := by
  have hc (i : ι) : IsCompact ((T i).hull g) := compact_simplexHull ((T i).free g)
  obtain ⟨hs, hconv⟩ := sortedSlice_compact_convex t ht
  apply cover_of_volume hs hconv (isCompact_iUnion hc) (iUnion_subset hsub) hpos
  exact (volume_iUnion_of_cells _ hc hdisj).trans hv

end
end Goldbach.DS6.Finite
