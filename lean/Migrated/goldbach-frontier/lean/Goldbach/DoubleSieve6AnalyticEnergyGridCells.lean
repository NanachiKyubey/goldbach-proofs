import Goldbach.DoubleSieve5TypeI2Grid

/-! Lift grid points to disjoint cells while keeping their assigned rational charts. -/

namespace Goldbach.DS6

open Finset MeasureTheory Function DS5Plan DoubleSieve5TypeI2Grid DoubleSieve5TypeI2Shell
open scoped Classical

noncomputable section

def gridRegion (X : ℕ) (E : Finset ℕ) : Set ℝ := ⋃ j ∈ E, cell X j

theorem gridRegion_subset {X : ℕ} {E : Finset ℕ} (hE : E ⊆ grid (P X)) :
    gridRegion X E ⊆ Set.Ico (0 : ℝ) 1 := by
  simp only [gridRegion, Set.iUnion_subset_iff]
  exact fun j hj => cell_subset (hE hj)

private theorem cell_real_volume (X j : ℕ) : volume.real (cell X j) = 1 / (P X : ℝ) := by
  rw [Measure.real, cell, Real.volume_Ico]
  have h : α_k X (j + 1) - α_k X j = 1 / (P X : ℝ) := by
    simp only [α_k, gridPoint, Nat.cast_add, Nat.cast_one, add_div, add_sub_cancel_left]
  rw [h, ENNReal.toReal_ofReal (by positivity)]

theorem gridRegion_volume (X : ℕ) (E : Finset ℕ) :
    volume.real (gridRegion X E) = (E.card : ℝ) / P X := by
  have h := integral_biUnion_finset (μ := volume) (f := fun _ : ℝ => (1 : ℝ)) E (s := cell X)
    (fun _ _ => measurableSet_Ico) (fun _ _ _ _ hne => cell_pairwise X hne)
    (fun _ _ => continuous_const.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self)
  simp only [setIntegral_const, smul_eq_mul, mul_one, cell_real_volume,
    sum_const, nsmul_eq_mul, mul_one_div] at h
  exact h

private def cellTag (X j : ℕ) : ℕ × ℕ × ℤ :=
  let d := cellArc X j (α_k X j)
  (d.q, d.num, d.shift)

private theorem cellTag_eq {X j : ℕ} (α : ℝ) :
    ((cellArc X j α).q, (cellArc X j α).num, (cellArc X j α).shift) = cellTag X j := rfl

/-- The selected chart of each grid point remains valid throughout its cell,
with at most a factor four in the squared reciprocal height. -/
theorem gridRegion_charts {X : ℕ} {E : Finset ℕ} {R : ℝ} (hX : 4 ≤ X)
    (hE : E ⊆ grid (P X)) (hHeight : ∀ j ∈ E, max 2 (2 * R) ≤ B_k X j) :
    ∃ U : wideCentres X → Set ℝ,
      (∀ i, MeasurableSet (U i)) ∧ Pairwise (Disjoint on U) ∧
      (⋃ i, U i) = gridRegion X E ∧ (∀ i, U i ⊆ wideCell X R i.val) ∧
      (∑ i : wideCentres X, ∫ α in U i,
        (x X / chartHeight X i.val.1 (α - centre i.val)) ^ 2) ≤
        4 * srAvg X E (fun j => (x X / B_k X j) ^ 2) := by
  let Eᵢ (i : wideCentres X) := E.filter fun j => cellTag X j = i.val
  let U (i : wideCentres X) := gridRegion X (Eᵢ i)
  have hP := SieveRangeLevels.P_pos X
  have hx : 0 ≤ x X := Nat.cast_nonneg X
  have hTag (j : ℕ) (hj : j ∈ E) : cellTag X j ∈ wideCentres X := by
    have hm : α_k X j ∈ cell X j := by
      refine ⟨le_rfl, ?_⟩
      exact div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self j) hP
    exact (arcWide_centre hX (cell_subset (hE hj) hm) (cellArc_wide (by omega) hm)).1
  let tag (j : ℕ) : wideCentres X :=
    if hj : j ∈ E then ⟨cellTag X j, hTag j hj⟩ else
      ⟨(1, 0, 0), by
        have hQ : 1 ≤ Q X := by
          apply Nat.le_floor
          rw [Nat.cast_one]
          exact Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr (by omega))
        simp [wideCentres, hQ, Nat.zero_lt_of_lt hQ]⟩
  have hTagEq (j : ℕ) (hj : j ∈ E) (i : wideCentres X) :
      tag j = i ↔ cellTag X j = i.val := by
    simp [tag, dif_pos hj, Subtype.ext_iff]
  have hFiber (i : wideCentres X) : Eᵢ i = E.filter fun j => tag j = i := by
    ext j
    simp only [Eᵢ, mem_filter]
    exact and_congr_right (fun hj => (hTagEq j hj i).symm)
  have hU (i : wideCentres X) : MeasurableSet (U i) :=
    MeasurableSet.biUnion (Eᵢ i).finite_toSet.countable fun _ _ => measurableSet_Ico
  have hDis : Pairwise (Disjoint on U) := by
    intro i l hil
    refine Set.disjoint_left.mpr ?_
    simp only [U, gridRegion, Set.mem_iUnion, Eᵢ, mem_filter]
    rintro α ⟨j, ⟨_, hj⟩, hα⟩ ⟨k, ⟨_, hk⟩, hβ⟩
    have hEq : j = k := by
      by_contra hne
      exact Set.disjoint_left.mp (cell_pairwise X hne) hα hβ
    subst k
    exact hil (Subtype.ext (hj.symm.trans hk))
  have hUnion : (⋃ i, U i) = gridRegion X E := by
    ext α
    simp only [U, gridRegion, Set.mem_iUnion, Eᵢ, mem_filter]
    constructor
    · rintro ⟨i, j, ⟨hj, _⟩, hα⟩
      exact ⟨j, hj, hα⟩
    · rintro ⟨j, hj, hα⟩
      exact ⟨tag j, j, ⟨hj, (hTagEq j hj _).mp rfl⟩, hα⟩
  let V (i : wideCentres X) (α : ℝ) := (x X / chartHeight X i.val.1 (α - centre i.val)) ^ (2 : ℕ)
  have hArc (i : wideCentres X) (j : ℕ) (hj : j ∈ Eᵢ i) (α : ℝ) (hα : α ∈ cell X j) :
      α ∈ wideCell X R i.val ∧ V i α ≤ 4 * (x X / B_k X j) ^ 2 := by
    obtain ⟨hjE, hjTag⟩ := mem_filter.mp hj
    let d := cellArc X j α
    have hd := cellArc_wide (by omega : 3 ≤ X) hα
    have htag : (d.q, d.num, d.shift) = i.val := (cellTag_eq α).trans hjTag
    have hβ := (arcWide_centre hX (cell_subset (hE hjE) hα) hd).2
    change α - centre (d.q, d.num, d.shift) = d.β at hβ
    rw [htag] at hβ
    have hq : d.q = i.val.1 := congrArg Prod.fst htag
    have hB : B_k X j / 2 ≤ B X d := by
      have h' := cellArc_height (by omega : 3 ≤ X) hα
      have h'' := (le_max_left _ _).trans (hHeight j hjE)
      change B_k X j - 1 ≤ B X d at h'
      linarith
    have hBr : 0 < B_k X j / 2 := by linarith [(le_max_left _ _).trans (hHeight j hjE)]
    have hR : R ≤ B_k X j / 2 := by linarith [(le_max_right _ _).trans (hHeight j hjE)]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hβ, ← hq]
      exact hd.2.2.2.2.1
    · rw [hβ, ← hq]
      exact hR.trans hB
    · dsimp only [V]
      rw [hβ, ← hq]
      have h := div_le_div_of_nonneg_left hx hBr hB
      exact (pow_le_pow_left₀ (div_nonneg hx (hBr.trans_le hB).le) h 2).trans_eq
        (by rw [div_div_eq_mul_div]; ring)
  refine ⟨U, hU, hDis, hUnion, fun i α hα => ?_, ?_⟩
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hα
    obtain ⟨hj', hα⟩ := Set.mem_iUnion.mp hj
    exact (hArc i j hj' α hα).1
  have hCont (i : wideCentres X) : Continuous (V i) := by
    have hq : 0 < (i.val.1 : ℝ) := Nat.cast_pos.mpr (wideCentre_bounds i).1
    dsimp only [V]
    refine (continuous_const.div ?_ (fun α => ?_)).pow _
    · unfold chartHeight
      fun_prop
    · unfold chartHeight
      positivity
  calc
    _ = ∑ i : wideCentres X, ∑ j ∈ Eᵢ i, ∫ α in cell X j, V i α := by
      refine sum_congr rfl fun i _ => ?_
      exact integral_biUnion_finset (Eᵢ i) (fun _ _ => measurableSet_Ico)
        (fun _ _ _ _ hne => cell_pairwise X hne)
        (fun j hj => (hCont i).integrableOn_Icc.mono_set
          ((cell_subset (hE (mem_filter.mp hj).1)).trans Set.Ico_subset_Icc_self))
    _ ≤ ∑ i : wideCentres X, ∑ j ∈ Eᵢ i, (4 * (x X / B_k X j) ^ 2) / (P X : ℝ) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j hj => ?_
      have hsub := (cell_subset (hE (mem_filter.mp hj).1)).trans Set.Ico_subset_Icc_self
      refine (setIntegral_mono_on ((hCont i).integrableOn_Icc.mono_set hsub)
        (continuous_const.integrableOn_Icc.mono_set hsub) measurableSet_Ico
        (fun α hα => (hArc i j hj α hα).2)).trans_eq ?_
      rw [setIntegral_const, smul_eq_mul, cell_real_volume]
      ring
    _ = _ := by
      simp_rw [hFiber]
      rw [sum_fiberwise, srAvg, ← mul_div_assoc, mul_sum, sum_div]

end

end Goldbach.DS6
