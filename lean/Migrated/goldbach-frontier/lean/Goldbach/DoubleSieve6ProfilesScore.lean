import Goldbach.DoubleSieve6ProfilesTypes
import Goldbach.DoubleSieve6Score

/-! The finite chamber tests used by both physical slots and by the signed
prime-measure replacement. -/

namespace Goldbach.DS6

open Finset
open scoped Classical

noncomputable section

def Grid.wallTests (g : Grid) (k : ℕ) : Finset (Finset (Fin k) × ℕ) :=
  (DS5Plan.properGroups ×ˢ g.groupKnots.toFinset) ∪
    ((univ : Finset (Fin k)) ×ˢ (g.shortLimit :: g.primeKnots).toFinset).image
      (fun p => ({p.1}, p.2))

abbrev Grid.Wall (g : Grid) (k : ℕ) := ↥(g.wallTests k)

def Grid.chamberTag {k : ℕ} (g : Grid) (u : Fin k → ℝ) : g.Wall k → Bool :=
  fun p => decide ((g.denominator : ℝ) * ∑ i ∈ p.val.1, u i < (p.val.2 : ℝ))

private theorem wall_singleton {k : ℕ} (g : Grid) (i : Fin k) {b : ℕ}
    (hb : b ∈ g.shortLimit :: g.primeKnots) : ({i}, b) ∈ g.wallTests k := by
  exact mem_union_right _ (mem_image.mpr ⟨(i, b), mem_product.mpr ⟨mem_univ _, List.mem_toFinset.mpr hb⟩, rfl⟩)

private theorem wall_proper {k : ℕ} (g : Grid) (S : Finset (Fin k)) (hS : S ∈ DS5Plan.properGroups)
    {b : ℕ} (hb : b ∈ g.groupKnots) : (S, b) ∈ g.wallTests k :=
  mem_union_left _ (mem_product.mpr ⟨hS, List.mem_toFinset.mpr hb⟩)

theorem Grid.wallTests_proper {k : ℕ} (g : Grid) (hk : 2 ≤ k) (p : g.Wall k) :
    p.val.1 ∈ DS5Plan.properGroups := by
  have hp := mem_union.mp p.property
  rcases hp with hp | hp
  · exact (mem_product.mp hp).1
  · obtain ⟨⟨i, b⟩, _, he⟩ := mem_image.mp hp
    rw [← he]
    apply DS5Chambers.proper_iff.mpr
    refine ⟨singleton_nonempty i, ?_⟩
    intro h
    have hc := congrArg Finset.card h
    simp at hc
    omega

private def Table.toNatTable (D : Table) : Finite.NatTable :=
  ⟨D.scale, D.entries.map fun (key, z) => (key, ⟨z.toNat, (-z).toNat⟩)⟩

private theorem Table.toNatTable_table (D : Table) : D.toNatTable.table = D := by
  have hz (z : ℤ) : (z.toNat : ℤ) - ((-z).toNat : ℤ) = z := by omega
  cases D
  simp only [Table.toNatTable, Finite.NatTable.table, List.map_map, Function.comp_def, DS5Score.Lanes.value, hz]
  simp

private def tagBelow {k : ℕ} (g : Grid) (tag : g.Wall k → Bool)
    (S : Finset (Fin k)) (b : ℕ) : Bool :=
  if h : (S, b) ∈ g.wallTests k then tag ⟨(S, b), h⟩ else false

private theorem tag_comparisons {k : ℕ} (g : Grid) (u : Fin k → ℝ) :
    Finite.Comparisons g (tagBelow g (g.chamberTag u)) u := by
  refine ⟨fun i b hb => ?_, fun S hS b hb => ?_⟩
  · simp [tagBelow, Grid.chamberTag, wall_singleton g i hb]
  · simp [tagBelow, Grid.chamberTag, wall_proper g S hS hb]

/-- The frozen table is constant on a complete chamber signature, including
the two side-bin tests and the optional aggregate test. -/
theorem Table.score_eq_of_chamberTag {g : Grid} {t : ℚ} (hg : g.Valid t) (D : Table)
    {k : ℕ} {u v : Fin k → ℝ} (h : g.chamberTag u = g.chamberTag v) :
    D.score g (.composite k u) = D.score g (.composite k v) := by
  have hu := Finite.eval_score g t hg D.toNatTable _ u (tag_comparisons g u)
  have hv := Finite.eval_score g t hg D.toNatTable _ v (tag_comparisons g v)
  rw [D.toNatTable_table] at hu hv
  exact hu.symm.trans (by rw [h]; exact hv)

theorem Grid.chamberTag_measurable (g : Grid) (k : ℕ) :
    Measurable (g.chamberTag (k := k)) := by
  apply measurable_pi_iff.mpr
  intro p
  have hS : Measurable (fun u : Fin k → ℝ => (g.denominator : ℝ) * ∑ i ∈ p.val.1, u i) :=
    measurable_const.mul (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)
  have hSet := measurableSet_lt hS (measurable_const (a := (p.val.2 : ℝ)))
  have hM : Measurable (fun u : Fin k → ℝ =>
      if (g.denominator : ℝ) * ∑ i ∈ p.val.1, u i < (p.val.2 : ℝ) then true else false) :=
    Measurable.ite hSet measurable_const measurable_const
  convert hM using 1
  funext u
  unfold Grid.chamberTag
  split_ifs <;> simp_all

/-- Dependence on the finite comparisons in a slot, at every degree. -/
def ChamberScore (g : Grid) (f : RoughType → ℝ) : Prop :=
  ∀ {k : ℕ} {u v : Fin k → ℝ}, g.chamberTag u = g.chamberTag v →
    f (.composite k u) = f (.composite k v)

theorem table_chamberScore {g : Grid} {t : ℚ} (hg : g.Valid t) (D : Table) :
    ChamberScore g (D.score g) :=
  fun h => D.score_eq_of_chamberTag hg h

private def scoreOfTag {g : Grid} {k : ℕ} (f : RoughType → ℝ) (tag : g.Wall k → Bool) : ℝ :=
  if h : ∃ u : Fin k → ℝ, g.chamberTag u = tag then f (.composite k h.choose) else 0

private theorem scoreOfTag_eq {g : Grid} {f : RoughType → ℝ} (hf : ChamberScore g f)
    {k : ℕ} (u : Fin k → ℝ) : scoreOfTag f (g.chamberTag u) = f (.composite k u) := by
  have hEx : ∃ v : Fin k → ℝ, g.chamberTag v = g.chamberTag u := ⟨u, rfl⟩
  rw [scoreOfTag, dif_pos hEx]
  exact hf hEx.choose_spec

theorem ChamberScore.measurable {g : Grid} {f : RoughType → ℝ} (hf : ChamberScore g f) (k : ℕ) :
    Measurable (fun u : Fin k → ℝ => f (.composite k u)) := by
  have hEq : (fun u : Fin k → ℝ => f (.composite k u)) =
      (scoreOfTag f : (g.Wall k → Bool) → ℝ) ∘ g.chamberTag := by
    funext u
    exact (scoreOfTag_eq hf u).symm
  rw [hEq]
  exact (measurable_of_countable _).comp (g.chamberTag_measurable k)

theorem ChamberScore.bounded {g : Grid} {f : RoughType → ℝ} (hf : ChamberScore g f) :
    ∃ B : ℝ, 0 ≤ B ∧ |f .prime| ≤ B ∧
      ∀ k ≤ 7, ∀ u : Fin k → ℝ, |f (.composite k u)| ≤ B := by
  have hFinite (k : ℕ) : ∃ C : ℝ, ∀ tag : g.Wall k → Bool, |scoreOfTag f tag| ≤ C := by
    let v := fun tag : g.Wall k → Bool => |scoreOfTag f tag|
    obtain ⟨C, hC⟩ := (Set.finite_range v).bddAbove
    exact ⟨C, fun tag => hC (Set.mem_range_self tag)⟩
  choose C hC using hFinite
  let B := |f .prime| + ∑ k ∈ range 8, |C k|
  have hsum : 0 ≤ ∑ k ∈ range 8, |C k| := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨B, add_nonneg (abs_nonneg _) hsum, le_add_of_nonneg_right hsum, ?_⟩
  intro k hk u
  have hk8 : k ∈ range 8 := mem_range.mpr (by omega)
  calc
    _ = |scoreOfTag f (g.chamberTag u)| := by rw [scoreOfTag_eq hf u]
    _ ≤ C k := hC k (g.chamberTag u)
    _ ≤ |C k| := le_abs_self _
    _ ≤ ∑ j ∈ range 8, |C j| := single_le_sum (fun j _ => abs_nonneg (C j)) hk8
    _ ≤ B := le_add_of_nonneg_left (abs_nonneg _)

end

end Goldbach.DS6
