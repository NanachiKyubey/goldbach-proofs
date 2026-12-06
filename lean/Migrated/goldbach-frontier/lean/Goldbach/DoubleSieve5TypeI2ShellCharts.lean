import Goldbach.DoubleSieve5Defs
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace Goldbach.DoubleSieve5TypeI2Shell

open Set MeasureTheory Function DS5Plan
open scoped Classical

noncomputable section

/-- Reduced rational centres, with the integer translates potentially meeting the circle. -/
def wideCentres (X : ℕ) : Finset (ℕ × ℕ × ℤ) :=
  ((Finset.Icc 1 (Q X)) ×ˢ ((Finset.range (Q X)) ×ˢ Finset.Icc (-1 : ℤ) 1)).filter
    fun i => i.2.1 < i.1 ∧ i.2.1.Coprime i.1

def centre (i : ℕ × ℕ × ℤ) : ℝ := (i.2.1 : ℝ) / i.1 + i.2.2

def wideCell (X : ℕ) (R : ℝ) (i : ℕ × ℕ × ℤ) : Set ℝ :=
  {α | |α - centre i| ≤ deltaQ X i.1 ∧ R ≤ (i.1 : ℝ) * (1 + x X * |α - centre i|)}

theorem measurable_wideCell (X : ℕ) (R : ℝ) (i : ℕ × ℕ × ℤ) :
    MeasurableSet (wideCell X R i) := by
  have hf : Measurable (fun α : ℝ => |α - centre i|) := by fun_prop
  have hg : Measurable (fun α : ℝ => (i.1 : ℝ) * (1 + x X * |α - centre i|)) := by fun_prop
  exact (measurableSet_le hf measurable_const).inter (measurableSet_le measurable_const hg)

theorem arcWide_centre {X : ℕ} (hX : 4 ≤ X) {α : ℝ} {d : ArcData}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) (hd : ArcWide X α d) :
    let i := (d.q, d.num, d.shift)
    i ∈ wideCentres X ∧ α - centre i = d.β := by
  obtain ⟨hq, hqQ, hnum, hcop, hβ, heq⟩ := hd
  have hq₀ : 0 < (d.q : ℝ) := by exact_mod_cast (show 0 < d.q from hq)
  have hq₁ : 1 ≤ (d.q : ℝ) := by exact_mod_cast hq
  have hx : 4 ≤ x X := by unfold x; exact_mod_cast hX
  have hs : 2 ≤ Real.sqrt (x X) := by
    have hh : Real.sqrt 4 ≤ Real.sqrt (x X) := Real.sqrt_le_sqrt hx
    norm_num at hh ⊢
    exact hh
  have hden : 2 ≤ (d.q : ℝ) * Real.sqrt (x X) :=
    (le_mul_of_one_le_left (by linarith only [hs]) hq₁ |> fun h => hs.trans h)
  have hd' : |d.β| ≤ 1 :=
    hβ.trans ((div_le_one (by positivity : 0 < (d.q : ℝ) * Real.sqrt (x X))).mpr hden)
  have hβ' := abs_le.mp hd'
  have hc0 : 0 ≤ (d.num : ℝ) / d.q := by positivity
  have hc1 : (d.num : ℝ) / d.q < 1 := (div_lt_one hq₀).2 (Nat.cast_lt.mpr hnum)
  have hshift : (-1 : ℤ) ≤ d.shift ∧ d.shift ≤ 1 := by
    have hh₁ : (-2 : ℝ) < (d.shift : ℝ) := by linarith only [heq, hα.1, hc1, hβ'.2]
    have hh₂ : (d.shift : ℝ) < 2 := by linarith only [heq, hα.2, hc0, hβ'.1]
    have hj₁ : (-2 : ℤ) < d.shift := by exact_mod_cast hh₁
    have hj₂ : d.shift < (2 : ℤ) := by exact_mod_cast hh₂
    omega
  constructor
  · refine Finset.mem_filter.mpr ⟨?_, hnum, hcop⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hq, hqQ⟩,
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hnum.trans_le hqQ), Finset.mem_Icc.mpr hshift⟩⟩
  · dsimp [centre]
    linarith only [heq]

theorem spectrum_subset_wideCells {X : ℕ} (hX : 4 ≤ X) {A : Finset ℕ} {level R : ℝ}
    {arc : ℝ → ArcData} (harc : ∀ α ∈ Set.Ico (0 : ℝ) 1, ArcWide X α (arc α)) :
    DS5Plan.spectrum X A level R arc ⊆ ⋃ i : wideCentres X, wideCell X R i.val := by
  intro α hα
  have ha := harc α hα.1
  obtain ⟨hi, hβ⟩ := arcWide_centre hX hα.1 ha
  refine Set.mem_iUnion.mpr ⟨⟨((arc α).q, (arc α).num, (arc α).shift), hi⟩, ?_⟩
  refine ⟨?_, ?_⟩
  · rw [hβ]
    exact ha.2.2.2.2.1
  · rw [hβ]
    exact hα.2.2

/-- Reselect charts measurably on the given measurable spectrum. Only membership
in the original spectrum is used, so the original assignment may be arbitrary. -/
theorem spectrum_disjoint_wideCells {X : ℕ} (hX : 4 ≤ X) {A : Finset ℕ} {level R : ℝ}
    {arc : ℝ → ArcData} (harc : ∀ α ∈ Set.Ico (0 : ℝ) 1, ArcWide X α (arc α))
    (hs : MeasurableSet (DS5Plan.spectrum X A level R arc)) :
    ∃ U : wideCentres X → Set ℝ,
      (∀ i, MeasurableSet (U i)) ∧ Pairwise (Disjoint on U) ∧
      (⋃ i, U i) = DS5Plan.spectrum X A level R arc ∧ ∀ i, U i ⊆ wideCell X R i.val := by
  let S := DS5Plan.spectrum X A level R arc
  let N := Fintype.card (wideCentres X)
  let E : wideCentres X ≃ Fin N := Fintype.equivFin _
  let F (i : Fin N) := S ∩ wideCell X R (E.symm i).val
  let U : wideCentres X → Set ℝ := fun i => disjointed F (E i)
  have hmf (i : Fin N) : MeasurableSet (F i) := hs.inter (measurable_wideCell _ _ _)
  have hmu (i : Fin N) : MeasurableSet (disjointed F i) := by
    rw [disjointed_eq_inter_compl]
    exact (hmf i).inter (MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => (hmf j).compl)
  refine ⟨U, fun i => hmu (E i), fun _ _ h => disjoint_disjointed F (E.injective.ne h), ?_, ?_⟩
  · change (⋃ i, disjointed F (E i)) = S
    rw [E.surjective.iUnion_comp, iUnion_disjointed]
    simp only [F, ← Set.inter_iUnion]
    have he := E.symm.surjective.iUnion_comp (fun i : wideCentres X => wideCell X R i.val)
    rw [he]
    exact inter_eq_left.mpr (spectrum_subset_wideCells hX harc)
  · intro i
    simpa only [U, F, Equiv.symm_apply_apply] using
      (disjointed_subset F (E i)).trans Set.inter_subset_right

/-- The total full-unit chart length. Integrating a full-unit bound of size
C*q over the wide arcs costs at most 4*C. -/
theorem wide_arc_length_sum {X : ℕ} (hX : 1 ≤ X) :
    ∑ q ∈ Finset.Icc 1 (Q X), (q : ℝ) * (2 * deltaQ X q) ≤ 4 := by
  have hx : 0 < x X := by unfold x; exact_mod_cast (show 0 < X from hX)
  have hp := Real.sqrt_pos.mpr hx
  have hcount : ((Finset.Icc 1 (Q X)).card : ℝ) ≤ Real.sqrt (x X) := by
    simpa only [Q, Nat.card_Icc, Nat.add_sub_cancel] using Nat.floor_le hp.le
  calc
    _ = ∑ _q ∈ Finset.Icc 1 (Q X), 4 / Real.sqrt (x X) := by
      refine Finset.sum_congr rfl fun q hq => ?_
      have hq₀ : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by have := (Finset.mem_Icc.mp hq).1; omega)
      unfold deltaQ
      field_simp
      norm_num
    _ = ((Finset.Icc 1 (Q X)).card : ℝ) * (4 / Real.sqrt (x X)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.sqrt (x X) * (4 / Real.sqrt (x X)) :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = _ := mul_div_cancel₀ _ hp.ne'

end

end Goldbach.DoubleSieve5TypeI2Shell
