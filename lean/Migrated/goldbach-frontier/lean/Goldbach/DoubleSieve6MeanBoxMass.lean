import Goldbach.DoubleSieve6VarianceAssembly
import Goldbach.DoubleSieve6ProfilesSymmetry
import Goldbach.DoubleSieve6MeanBoundary
import Batteries.Tactic.OpenPrivate

/-! Identification of the finite box masses with the exact sorted type measure. -/

namespace Goldbach.DS6

open Finset MeasureTheory DS5Mean DS5Plan DS5Profile
open scoped Classical

noncomputable section

open private reciprocal from Goldbach.DoubleSieve5ProfilesAuxHalo
open private scoreDensity scoreDensity_integrable integral_scoreDensity typeMean_scoreDensity layout_ninth
  from Goldbach.DoubleSieve6MeanBoundary

private theorem cutSlice_bounds {k : ℕ} {t : ℝ} (ht : 0 ≤ t) {y : Fin k → ℝ}
    (hy : y ∈ cutSlice 1 t) (i : Fin (k + 1)) :
    0 ≤ closeSlice y i ∧ closeSlice y i ≤ 1 :=
  ⟨ht.trans (hy i), (single_le_sum (fun j _ => ht.trans (hy j)) (mem_univ i)).trans_eq (closeAt_sum 1 y)⟩

private theorem chart_cut_iff {k : ℕ} (t : ℝ) (σ : Equiv.Perm (Fin (k + 1))) (y : Fin k → ℝ) :
    chartPerm σ y ∈ cutSlice 1 t ↔ y ∈ cutSlice 1 t := by
  change (∀ i, t ≤ closeSlice (chartPerm σ y) i) ↔ ∀ i, t ≤ closeSlice y i
  rw [closeSlice_chartPerm]
  constructor
  · intro h i
    obtain ⟨j, rfl⟩ := σ.surjective i
    exact h j
  · intro h i
    exact h (σ i)

private theorem integral_sorted_chart {k : ℕ} (t : ℚ) (A : (Fin k → ℝ) → ℝ)
    (hA : ∀ σ y, A (chartPerm σ y) = A y)
    (hI : Integrable ((sortedSlice t k).indicator A)) :
    (∫ y, (cutSlice 1 (t : ℝ)).indicator A y) =
      ((k + 1).factorial : ℝ) * ∫ y, (sortedSlice t k).indicator A y := by
  let S := sortedSlice t k
  let D : Set (Fin k → ℝ) := cutSlice 1 (t : ℝ)
  let G (σ : Equiv.Perm (Fin (k + 1))) (y : Fin k → ℝ) := S.indicator A (chartPerm σ y)
  have hI' (σ : Equiv.Perm (Fin (k + 1))) : Integrable (G σ) :=
    (chartPerm_measurePreserving σ).integrable_comp_of_integrable hI
  have htied : ∀ᵐ y : Fin k → ℝ ∂volume, Function.Injective (closeSlice y) := by
    have h (i j : Fin (k + 1)) : ∀ᵐ y : Fin k → ℝ ∂volume,
        closeSlice y i = closeSlice y j → i = j := by
      by_cases hij : i = j
      · exact Filter.Eventually.of_forall (fun _ _ => hij)
      · apply ae_iff.mpr
        simpa only [hij, imp_false, not_not] using volume_chartTie hij
    simpa only [Function.Injective, ae_all_iff] using h
  have he : (fun y => D.indicator A y) =ᵐ[volume] fun y => ∑ σ, G σ y := by
    filter_upwards [htied] with y hInj
    by_cases hy : y ∈ D
    · let σ := Tuple.sort (closeSlice y)
      have hσ : chartPerm σ y ∈ S := by
        exact ⟨by rw [closeSlice_chartPerm]; exact Tuple.monotone_sort _, (chart_cut_iff _ _ _).mpr hy⟩
      rw [Set.indicator_of_mem hy, sum_eq_single_of_mem σ (mem_univ σ)]
      · change A y = S.indicator A (chartPerm σ y)
        rw [Set.indicator_of_mem hσ, hA]
      · intro τ _ hτσ
        apply Set.indicator_of_notMem
        intro hτ
        have h₁ := hτ.1
        have h₂ := hσ.1
        rw [closeSlice_chartPerm] at h₁ h₂
        have hu := Tuple.unique_monotone h₁ h₂
        exact hτσ (Equiv.ext fun i => hInj (congrFun hu i))
    · rw [Set.indicator_of_notMem hy]
      symm
      apply sum_eq_zero
      intro σ _
      exact Set.indicator_of_notMem (fun h : chartPerm σ y ∈ S => hy ((chart_cut_iff _ _ _).mp h.2)) _
  rw [integral_congr_ae he, integral_finsetSum _ (fun σ _ => hI' σ)]
  have hG (σ : Equiv.Perm (Fin (k + 1))) : (∫ y, G σ y) = ∫ y, S.indicator A y := by
    have hP : MeasurePreserving (chartEquiv σ) (volume : Measure (Fin k → ℝ)) volume :=
      chartPerm_measurePreserving σ
    exact hP.integral_comp' (S.indicator A)
  simp_rw [hG]
  simp [Fintype.card_perm, nsmul_eq_mul, S]

private theorem ae_chart_ne {k : ℕ} (hk : 1 ≤ k) (i : Fin (k + 1)) (v : ℝ) :
    ∀ᵐ y : Fin k → ℝ ∂volume, closeSlice y i ≠ v := by
  have hProper : ({i} : Finset (Fin (k + 1))) ≠ univ := by
    intro h
    have h' := congrArg Finset.card h
    simp at h'
    omega
  apply ae_iff.mpr
  simpa only [not_not, sum_singleton] using Finite.volume_groupWall {i} (by simp) hProper v

/-- The sum of labelled coarea kernels with factorial normalization gives the
frozen sorted density for each composite degree. -/
theorem BoxLabels.degree_mass {J k : ℕ} (b : BoxLabels J) {g : Grid} {t : ℚ}
    (hg : g.Valid t) (ht : (1 / 8 : ℚ) < t) (ht' : t < 1 / 7) (hJ : 0 < J) (hk : 1 ≤ k) :
    (∑ j : FineCell J (k + 1), b.degreeCoeff j * fineMass g.roughLayout j) =
      ∫ y in sortedSlice t k, b.typeScore (.composite (k + 1) (closeSlice y)) / ∏ i, closeSlice y i := by
  have htR : (1 / 8 : ℝ) < (t : ℝ) := by
    have h : ((1 / 8 : ℚ) : ℝ) < (t : ℝ) := Rat.cast_lt.mpr ht
    norm_num at h ⊢
    exact h
  have htR' : (t : ℝ) < (1 / 7 : ℝ) := by
    have h : (t : ℝ) < ((1 / 7 : ℚ) : ℝ) := Rat.cast_lt.mpr ht'
    norm_num at h ⊢
    exact h
  let T := (t : ℝ)
  have ht₀ : 0 < T := by dsimp [T]; linarith
  let D : Set (Fin k → ℝ) := cutSlice 1 T
  let S := sortedSlice t k
  let B (j : FineCell J (k + 1)) (i : Fin (k + 1)) :=
    (max (fineLo J (j i)) T, max (fineHi J (j i)) T)
  let M (j : FineCell J (k + 1)) := boxKernel (B j) 1
  let A (y : Fin k → ℝ) := b.composite (k + 1) (sortedCell (fineCellOf J (closeSlice y))) * reciprocal y
  have hB (j : FineCell J (k + 1)) (i : Fin (k + 1)) :
      (1 / 8 : ℝ) ≤ (B j i).1 ∧ (B j i).1 ≤ (B j i).2 ∧ (B j i).2 ≤ 2 :=
    fineExponents_bounded hJ htR.le (by linarith) j _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
  have hm (j : FineCell J (k + 1)) : fineMass g.roughLayout j = ∫ y, M j y := by
    unfold fineMass
    rw [Grid.roughLayout_cutoff, hg.exponent_eq]
    exact sliceDensity_integral_fin (by norm_num : (0 : ℝ) < 1 / 8) (B j) (hB j) 1
  have hM (j : FineCell J (k + 1)) : Integrable (M j) :=
    boxKernel_integrable (by norm_num : (0 : ℝ) < 1 / 8) (hB j) 1
  have hA (σ : Equiv.Perm (Fin (k + 1))) (y : Fin k → ℝ) : A (chartPerm σ y) = A y := by
    simp only [A, closeSlice_chartPerm, fineCellOf_perm, sortedCell_perm]
    congr 1
    change 1 / (∏ i, closeSlice (chartPerm σ y) i) = 1 / (∏ i, closeSlice y i)
    rw [closeSlice_chartPerm]
    exact congrArg (fun q : ℝ => 1 / q) (Equiv.prod_comp σ (closeSlice y))
  have hSD : S.indicator A = scoreDensity t b.typeScore := by
    funext y
    by_cases hy : y ∈ S
    · simp only [S, scoreDensity, Set.indicator_of_mem hy, BoxLabels.typeScore, A,
        sortedCell_eq_of_monotone (fineCellOf_mono hy.1)]
    · rw [Set.indicator_of_notMem hy, scoreDensity, Set.indicator_of_notMem hy]
  let C := ∑ j : FineCell J (k + 1), |b.composite (k + 1) j|
  have hI : Integrable (S.indicator A) := by
    rw [hSD]
    refine scoreDensity_integrable hg (layout_ninth hg ht) (B := C)
      (sum_nonneg fun _ _ => abs_nonneg _) ((measurable_of_countable _).comp (fineCellOf_measurable J))
      (fun u => ?_)
    change |b.composite (k + 1) (fineCellOf J u)| ≤ ∑ j, |b.composite (k + 1) j|
    exact single_le_sum (f := fun j : FineCell J (k + 1) => |b.composite (k + 1) j|)
      (fun _ _ => abs_nonneg _) (mem_univ (fineCellOf J u))
  have hNull : ∀ᵐ y : Fin k → ℝ ∂volume,
      (∀ i, closeSlice y i ≠ T) ∧
      (∀ i j, closeSlice y i ≠ fineLo J j ∧ closeSlice y i ≠ fineHi J j) := by
    apply (ae_all_iff.mpr (fun i => ae_chart_ne hk i T)).and
    exact ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      (ae_chart_ne hk i (fineLo J j)).and (ae_chart_ne hk i (fineHi J j))
  have hEq : (fun y => ∑ j : FineCell J (k + 1), b.degreeCoeff j * M j y) =ᵐ[volume]
      fun y => ((k + 1).factorial : ℝ)⁻¹ * D.indicator A y := by
    filter_upwards [hNull] with y hT
    let u := closeSlice y
    let c := fineCellOf J u
    have hTest (j : FineCell J (k + 1)) (i : Fin (k + 1)) :
        u i ∈ Set.Ioc (B j i).1 (B j i).2 ↔ T ≤ u i ∧ u i ∈ Set.Ico (fineLo J (j i)) (fineHi J (j i)) := by
      change (max (fineLo J (j i)) T < u i ∧ u i ≤ max (fineHi J (j i)) T) ↔
        T ≤ u i ∧ fineLo J (j i) ≤ u i ∧ u i < fineHi J (j i)
      simp only [max_lt_iff, le_max_iff]
      obtain ⟨hLo, hHi⟩ := hT.2 i (j i)
      constructor
      · rintro ⟨⟨hlo, hcut⟩, hhi⟩
        exact ⟨hcut.le, hlo.le, (hhi.resolve_right hcut.not_ge).lt_of_ne hHi⟩
      · rintro ⟨hcut, hlo, hhi⟩
        exact ⟨⟨hlo.lt_of_ne hLo.symm, hcut.lt_of_ne (hT.1 i).symm⟩, Or.inl hhi.le⟩
    have hAll (j : FineCell J (k + 1)) :
        (∀ i, u i ∈ Set.Ioc (B j i).1 (B j i).2) ↔ y ∈ D ∧ c = j := by
      simp_rw [hTest]
      constructor
      · intro h
        have hcut : y ∈ D := fun i => (h i).1
        exact ⟨hcut, fineCell_eq_of_mem hJ (cutSlice_bounds ht₀.le hcut) (fun i => (h i).2)⟩
      · rintro ⟨hcut, rfl⟩ i
        exact ⟨hcut i, fineCellOf_bounds hJ u i (cutSlice_bounds ht₀.le hcut i)⟩
    have hKernel (j : FineCell J (k + 1)) :
        M j y = if y ∈ D ∧ c = j then reciprocal y else 0 := by
      by_cases h : ∀ i, u i ∈ Set.Ioc (B j i).1 (B j i).2
      · rw [if_pos ((hAll j).mp h)]
        calc
          M j y = ∏ i, 1 / u i := prod_congr rfl fun i _ => Set.indicator_of_mem (h i) _
          _ = reciprocal y := by rw [prod_div_distrib, prod_const_one]; rfl
      · rw [if_neg (mt (hAll j).mpr h)]
        push Not at h
        obtain ⟨i, hi⟩ := h
        exact prod_eq_zero (mem_univ i) (Set.indicator_of_notMem hi _)
    by_cases hy : y ∈ D
    · rw [Set.indicator_of_mem hy, sum_eq_single_of_mem c (mem_univ c)]
      · rw [hKernel, if_pos ⟨hy, rfl⟩]
        simp only [BoxLabels.degreeCoeff, A, c]
        ring
      · intro j _ hj
        rw [hKernel, if_neg (fun h => hj h.2.symm), mul_zero]
    · rw [Set.indicator_of_notMem hy, mul_zero]
      exact sum_eq_zero fun j _ => by rw [hKernel, if_neg (fun h => hy h.1), mul_zero]
  have hfact : ((k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  calc
    _ = ∫ y, ∑ j : FineCell J (k + 1), b.degreeCoeff j * M j y := by
      rw [integral_finsetSum _ (fun j _ => (hM j).const_mul _)]
      exact sum_congr rfl fun j _ => by rw [hm, integral_const_mul]
    _ = ((k + 1).factorial : ℝ)⁻¹ * ∫ y, D.indicator A y := by
      rw [integral_congr_ae hEq, integral_const_mul]
    _ = ∫ y, S.indicator A y := by
      rw [integral_sorted_chart t A hA hI]
      field_simp <;> rfl
    _ = _ := by rw [hSD, integral_scoreDensity]

/-- Finite box masses, with the prime atom, give precisely the certificate mean. -/
theorem BoxLabels.mass_sum {J : ℕ} (b : BoxLabels J) {g : Grid} {t : ℚ}
    (hg : g.Valid t) (ht : (1 / 8 : ℚ) < t) (ht' : t < 1 / 7) (hJ : 0 < J) :
    b.prime + (∑ k ∈ Icc 1 6, ∑ j : FineCell J (k + 1), b.degreeCoeff j * fineMass g.roughLayout j) =
      typeMean t b.typeScore := by
  rw [typeMean_scoreDensity ht ht']
  congr 1
  exact sum_congr rfl fun k hk => (BoxLabels.degree_mass b hg ht ht' hJ (mem_Icc.mp hk).1).trans
    (integral_scoreDensity t b.typeScore).symm

end

end Goldbach.DS6
