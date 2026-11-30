import Mathlib

/-!
Cut lemma for the no-three-in-line problem (route: prove-a-uniform-net-gain).

Statement: a label set in `Fin x1 × Fin 4` with at most two labels per column can be
completed to a set with exactly two labels per column, whose complement again has
exactly two labels per column.

Method.  For every column `c` the used labels form a finset `colSet x2 c ⊆ Fin 4`
of cardinality at most `2`, so its complement in `Fin 4` has at least two elements;
choose two distinct labels `f c ≠ g c` outside the used ones.  The complement set is
the disjoint union over the columns of the two labels `{f c, g c}` (two points per
column, hence `2 * x1` points in total), and the completed set is the disjoint union
over the columns of the remaining two labels.  The used labels avoid `f c` and `g c`
by construction, so the original set is contained in the completion.  No estimate is
used: the statement is pure finite combinatorics.
-/

namespace Conjectures.Cuts.Task4b13d17af1b9966c1fc38beb_aux

variable {n : ℕ}

/-- The set of labels used in column `c`. -/
def colSet (x2 : Finset (Fin n × Fin (4 : ℕ))) (c : Fin n) : Finset (Fin (4 : ℕ)) :=
  (x2.filter (fun p => p.1 = c)).image Prod.snd

lemma mem_colSet {x2 : Finset (Fin n × Fin (4 : ℕ))} {c : Fin n} {y : Fin (4 : ℕ)} :
    y ∈ colSet x2 c ↔ (c, y) ∈ x2 := by
  unfold colSet
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨p, ⟨hp, hpc⟩, hy⟩
    have hpeq : p = (c, y) := by
      cases p with
      | mk a b => simp_all
    exact hpeq ▸ hp
  · intro h
    exact ⟨(c, y), ⟨h, rfl⟩, rfl⟩

lemma card_colSet_le {x2 : Finset (Fin n × Fin (4 : ℕ))} {c : Fin n}
    (h : ∀ c' : Fin n, (x2.filter (fun p => p.1 = c')).card ≤ 2) :
    (colSet x2 c).card ≤ 2 :=
  le_trans Finset.card_image_le (h c)

lemma exists_pair {x2 : Finset (Fin n × Fin (4 : ℕ))}
    (h : ∀ c : Fin n, (x2.filter (fun p => p.1 = c)).card ≤ 2) (c : Fin n) :
    ∃ a b : Fin (4 : ℕ), a ≠ b ∧ a ∉ colSet x2 c ∧ b ∉ colSet x2 c := by
  have hS : (colSet x2 c).card ≤ 2 := card_colSet_le h
  have hT : 2 ≤ (Finset.univ \ colSet x2 c).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    have h4 : (Finset.univ : Finset (Fin (4 : ℕ))).card = 4 := by simp
    omega
  obtain ⟨a, b, ha, hb, hab⟩ :=
    Finset.one_lt_card_iff.mp (by omega : 1 < (Finset.univ \ colSet x2 c).card)
  exact ⟨a, b, hab, (Finset.mem_sdiff.mp ha).2, (Finset.mem_sdiff.mp hb).2⟩

/-- The two chosen labels of column `c`, as a set of grid points. -/
def pairSet (f g : Fin n → Fin (4 : ℕ)) (c : Fin n) : Finset (Fin n × Fin (4 : ℕ)) :=
  ({f c, g c} : Finset (Fin (4 : ℕ))).image (fun y => (c, y))

/-- The two remaining labels of column `c`, as a set of grid points. -/
def restSet (f g : Fin n → Fin (4 : ℕ)) (c : Fin n) : Finset (Fin n × Fin (4 : ℕ)) :=
  ((Finset.univ : Finset (Fin (4 : ℕ))) \ {f c, g c}).image (fun y => (c, y))

lemma mem_pairSet {f g : Fin n → Fin (4 : ℕ)} {c : Fin n} {p : Fin n × Fin (4 : ℕ)} :
    p ∈ pairSet f g c ↔ p = (c, f c) ∨ p = (c, g c) := by
  unfold pairSet
  simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨y, (rfl | rfl), rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨f c, Or.inl rfl, rfl⟩
    · exact ⟨g c, Or.inr rfl, rfl⟩

lemma mem_restSet {f g : Fin n → Fin (4 : ℕ)} {c : Fin n} {p : Fin n × Fin (4 : ℕ)} :
    p ∈ restSet f g c ↔ p = (c, p.2) ∧ p.2 ≠ f c ∧ p.2 ≠ g c := by
  unfold restSet
  rw [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [Finset.mem_sdiff] at hy
    have hnot : y ≠ f c ∧ y ≠ g c := by
      constructor <;> intro h
      · exact hy.2 (Finset.mem_insert.mpr (Or.inl h))
      · exact hy.2 (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))
    exact ⟨rfl, hnot.1, hnot.2⟩
  · rintro ⟨hpeq, h1, h2⟩
    refine ⟨p.2, ?_, hpeq.symm⟩
    rw [Finset.mem_sdiff]
    exact ⟨Finset.mem_univ _, by simp [h1, h2]⟩

lemma card_pairSet {f g : Fin n → Fin (4 : ℕ)} {c : Fin n} (hfg : f c ≠ g c) :
    (pairSet f g c).card = 2 := by
  unfold pairSet
  rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
  exact Finset.card_pair hfg

lemma card_restSet {f g : Fin n → Fin (4 : ℕ)} {c : Fin n} (hfg : f c ≠ g c) :
    (restSet f g c).card = 2 := by
  unfold restSet
  rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
  have hsub : ({f c, g c} : Finset (Fin (4 : ℕ))) ⊆ Finset.univ := Finset.subset_univ _
  rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair hfg]
  have h4 : (Finset.univ : Finset (Fin (4 : ℕ))).card = 4 := by simp
  omega

lemma disjoint_pairSet (f g : Fin n → Fin (4 : ℕ)) {c c' : Fin n} (h : c ≠ c') :
    Disjoint (pairSet f g c) (pairSet f g c') := by
  rw [Finset.disjoint_left]
  intro p hp hp'
  rcases mem_pairSet.mp hp with h1 | h1 <;> rcases mem_pairSet.mp hp' with h2 | h2
  all_goals exact h (congrArg Prod.fst (h1.symm.trans h2))

lemma disjoint_restSet (f g : Fin n → Fin (4 : ℕ)) {c c' : Fin n} (h : c ≠ c') :
    Disjoint (restSet f g c) (restSet f g c') := by
  rw [Finset.disjoint_left]
  intro p hp hp'
  rcases mem_restSet.mp hp with ⟨hpc, -, -⟩
  rcases mem_restSet.mp hp' with ⟨hpc', -, -⟩
  exact h ((congrArg Prod.fst hpc).symm.trans (congrArg Prod.fst hpc'))

lemma mem_biUnion_pairSet (f g : Fin n → Fin (4 : ℕ)) (p : Fin n × Fin (4 : ℕ)) :
    p ∈ Finset.univ.biUnion (pairSet f g) ↔ p.2 = f p.1 ∨ p.2 = g p.1 := by
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨c, -, hc⟩
    rcases mem_pairSet.mp hc with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (h | h)
    · exact ⟨p.1, Finset.mem_univ _, mem_pairSet.mpr (Or.inl (by
        have : p = (p.1, p.2) := Prod.ext rfl rfl
        rw [this, h]))⟩
    · exact ⟨p.1, Finset.mem_univ _, mem_pairSet.mpr (Or.inr (by
        have : p = (p.1, p.2) := Prod.ext rfl rfl
        rw [this, h]))⟩

lemma mem_biUnion_restSet (f g : Fin n → Fin (4 : ℕ)) (p : Fin n × Fin (4 : ℕ)) :
    p ∈ Finset.univ.biUnion (restSet f g) ↔ p.2 ≠ f p.1 ∧ p.2 ≠ g p.1 := by
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨c, -, hc⟩
    rcases mem_restSet.mp hc with ⟨hpc, h1, h2⟩
    have hc1 : p.1 = c := congrArg Prod.fst hpc
    rw [hc1]
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨p.1, Finset.mem_univ _, mem_restSet.mpr ⟨Prod.ext rfl rfl, h1, h2⟩⟩

end Conjectures.Cuts.Task4b13d17af1b9966c1fc38beb_aux

open Conjectures.Cuts.Task4b13d17af1b9966c1fc38beb_aux

theorem Conjectures.Cuts.Task4b13d17af1b9966c1fc38beb :
  ∀ (x1 : ℕ) (x2 : Finset (Fin x1 × Fin (4 : ℕ))), (∀ (x3 : Fin x1), {x4 ∈ x2 | x4.1 = x3}.card ≤ (2 : ℕ)) → ∃ (x4 : Finset (Fin x1 × Fin (4 : ℕ))) (x5 : Finset (Fin x1 × Fin (4 : ℕ))), x2 ⊆ x4 ∧ x4.card = (2 : ℕ) * x1 ∧ (∀ (x6 : Fin x1 × Fin (4 : ℕ)), x6 ∈ x5 ↔ x6 ∉ x4) ∧ x5.card ≤ (2 : ℕ) * x1 ∧ ∀ (x6 : Fin x1), ∃ (x7 : Fin (4 : ℕ)) (x8 : Fin (4 : ℕ)), x7 ≠ x8 ∧ ∀ (x9 : Fin (4 : ℕ)), (x6, x9) ∈ x5 ↔ x9 = x7 ∨ x9 = x8 := by
  intro x1 x2 h
  have hpair : ∀ c : Fin x1, ∃ a b : Fin (4 : ℕ),
      a ≠ b ∧ a ∉ colSet x2 c ∧ b ∉ colSet x2 c := fun c => exists_pair h c
  choose f g hfg hf hg using hpair
  have hdisjP : ((Finset.univ : Finset (Fin x1)) : Set (Fin x1)).PairwiseDisjoint (pairSet f g) := by
    intro c _ c' _ hcc'
    exact disjoint_pairSet f g hcc'
  have hdisjR : ((Finset.univ : Finset (Fin x1)) : Set (Fin x1)).PairwiseDisjoint (restSet f g) := by
    intro c _ c' _ hcc'
    exact disjoint_restSet f g hcc'
  refine ⟨Finset.univ.biUnion (restSet f g), Finset.univ.biUnion (pairSet f g), ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hy : p.2 ∈ colSet x2 p.1 := mem_colSet.mpr hp
    refine Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_univ _, mem_restSet.mpr ?_⟩
    exact ⟨Prod.ext rfl rfl, fun h => hf p.1 (h ▸ hy), fun h => hg p.1 (h ▸ hy)⟩
  · rw [Finset.card_biUnion hdisjR]
    have hall : ∀ c ∈ (Finset.univ : Finset (Fin x1)), (restSet f g c).card = 2 :=
      fun c _ => card_restSet (hfg c)
    rw [Finset.sum_congr rfl hall, Finset.sum_const, Finset.card_fin, smul_eq_mul,
      Nat.mul_comm]
  · intro p
    rw [mem_biUnion_pairSet, mem_biUnion_restSet]
    constructor
    · rintro (h | h)
      · rintro ⟨h1, -⟩; exact h1 h
      · rintro ⟨-, h2⟩; exact h2 h
    · intro h
      by_cases h1 : p.2 = f p.1
      · exact Or.inl h1
      · by_cases h2 : p.2 = g p.1
        · exact Or.inr h2
        · exact absurd ⟨h1, h2⟩ h
  · rw [Finset.card_biUnion hdisjP]
    have hall : ∀ c ∈ (Finset.univ : Finset (Fin x1)), (pairSet f g c).card = 2 :=
      fun c _ => card_pairSet (hfg c)
    rw [Finset.sum_congr rfl hall, Finset.sum_const, Finset.card_fin, smul_eq_mul,
      Nat.mul_comm]
  · intro c
    refine ⟨f c, g c, hfg c, fun y => ?_⟩
    rw [mem_biUnion_pairSet]
