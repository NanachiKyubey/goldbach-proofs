import Goldbach.Barrier2Defs
import Mathlib.Data.Finset.Sort

/-! # Adjacent pairs and their reflected intervals -/

namespace Goldbach

open Finset

lemma barrier2Cutoff_le (N : ℕ) : barrier2Cutoff N ≤ (N - 1) / 2 :=
  Nat.findGreatest_le _

lemma barrier2Cutoff_spec (N : ℕ) : (barrier2Frozen N (barrier2Cutoff N)).card ≤ 3 := by
  unfold barrier2Cutoff
  refine Nat.findGreatest_spec (P := fun cutoff => (barrier2Frozen N cutoff).card ≤ 3)
    (Nat.zero_le _) ?_
  have h : barrier2Frozen N 0 = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    simp only [barrier2Frozen, barrier2LowerPartners, mem_filter, mem_range] at hp
    have := hp.1.2.1.two_le
    omega
  simp [h]

/-- A cutoff in the lower half is covered exactly when it uses at most three frozen pairs. -/
theorem le_barrier2Cutoff_iff {N T : ℕ} : T ≤ barrier2Cutoff N ↔
    T ≤ (N - 1) / 2 ∧ (barrier2Frozen N T).card ≤ 3 := by
  constructor
  · intro h
    refine ⟨h.trans (barrier2Cutoff_le N), ?_⟩
    have hsub : barrier2Frozen N T ⊆ barrier2Frozen N (barrier2Cutoff N) := by
      intro p hp
      obtain ⟨hp, hpt⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨hp, hpt.trans h⟩
    exact (card_le_card hsub).trans (barrier2Cutoff_spec N)
  · rintro ⟨hT, hcount⟩
    exact Nat.le_findGreatest hT hcount

/-- The exact range always contains `2`, `3`, and `5`. -/
theorem barrier2Cutoff_ge_five {N : ℕ} (hN : 17 ≤ N) : 5 ≤ barrier2Cutoff N := by
  refine le_barrier2Cutoff_iff.mpr ⟨by omega, ?_⟩
  have hs : barrier2Frozen N 5 ⊆ ({2, 3, 5} : Finset ℕ) := by
    intro p hp
    simp only [barrier2Frozen, barrier2LowerPartners, mem_filter, mem_range] at hp
    have hp2 := hp.1.2.1.two_le
    have hp4 : p ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hp.1.2.1)
    simp only [mem_insert, mem_singleton]
    omega
  exact (card_le_card hs).trans (by decide)

namespace Barrier2

lemma lower_mem {N p : ℕ} : p ∈ barrier2LowerPartners N ↔
    p < N ∧ p.Prime ∧ p < N - p ∧ (N - p).Prime := by
  simp [barrier2LowerPartners]

def eligible (N : ℕ) : Finset ℕ :=
  (barrier2LowerPartners N).filter (barrier2Cutoff N < ·)

lemma eligible_mem {N p : ℕ} : p ∈ eligible N ↔
    p ∈ barrier2LowerPartners N ∧ barrier2Cutoff N < p := by
  simp [eligible]

def blockCount (N : ℕ) : ℕ := (eligible N).card / 2

abbrev Block (N : ℕ) := Fin (blockCount N)

abbrev Edge (N : ℕ) := Block N × Bool

lemma blockCount_le (N : ℕ) : blockCount N ≤ N := by
  have h : eligible N ⊆ range N := fun _ hp => mem_range.mpr (lower_mem.mp (eligible_mem.mp hp).1).1
  have := card_le_card h
  rw [card_range] at this
  unfold blockCount
  omega

def choiceIndex {N : ℕ} (i : Block N) : Fin N := i.castLE (blockCount_le N)

lemma choiceIndex_injective (N : ℕ) : Function.Injective (@choiceIndex N) :=
  fun _ _ h => Fin.ext (congrArg (fun i : Fin N => i.val) h)

def firstRank {N : ℕ} (i : Block N) : Fin (eligible N).card :=
  ⟨2 * (i : ℕ), by have := i.isLt; unfold blockCount at this; omega⟩

def secondRank {N : ℕ} (i : Block N) : Fin (eligible N).card :=
  ⟨2 * (i : ℕ) + 1, by have := i.isLt; unfold blockCount at this; omega⟩

def first {N : ℕ} (i : Block N) : ℕ := (eligible N).orderEmbOfFin rfl (firstRank i)

def second {N : ℕ} (i : Block N) : ℕ := (eligible N).orderEmbOfFin rfl (secondRank i)

lemma first_mem {N : ℕ} (i : Block N) : first i ∈ eligible N :=
  (eligible N).orderEmbOfFin_mem rfl _

lemma second_mem {N : ℕ} (i : Block N) : second i ∈ eligible N :=
  (eligible N).orderEmbOfFin_mem rfl _

lemma first_lt_second {N : ℕ} (i : Block N) : first i < second i :=
  (eligible N).orderEmbOfFin rfl |>.strictMono (by change 2 * (i : ℕ) < 2 * (i : ℕ) + 1; omega)

lemma second_lt_first {N : ℕ} {i j : Block N} (h : i < j) : second i < first j := by
  apply (eligible N).orderEmbOfFin rfl |>.strictMono
  change 2 * (i : ℕ) + 1 < 2 * (j : ℕ)
  change (i : ℕ) < (j : ℕ) at h
  exact by omega

/-- The endpoints of the low interval and its reflected interval, in increasing order. -/
def left {N : ℕ} (e : Edge N) : ℕ := if e.2 then N - second e.1 else first e.1

def right {N : ℕ} (e : Edge N) : ℕ := if e.2 then N - first e.1 else second e.1

lemma left_lt_right {N : ℕ} (e : Edge N) : left e < right e := by
  obtain ⟨i, b⟩ := e
  have h := first_lt_second i
  have hs := (lower_mem.mp (eligible_mem.mp (second_mem i)).1).1
  cases b <;> simp only [left, right, Bool.false_eq_true, if_false, if_true] <;> omega

lemma edge_lt {N : ℕ} (i j : Block N) : right (i, false) < left (j, true) := by
  have hi := (lower_mem.mp (eligible_mem.mp (second_mem i)).1).2.2.1
  have hj := (lower_mem.mp (eligible_mem.mp (second_mem j)).1).2.2.1
  change second i < N - second j
  omega

lemma edge_sep {N : ℕ} {e f : Edge N} (h : e ≠ f) :
    right e < left f ∨ right f < left e := by
  obtain ⟨i, b⟩ := e
  obtain ⟨j, c⟩ := f
  cases b <;> cases c
  · have hij : i ≠ j := fun he => h (by rw [he])
    rcases lt_or_gt_of_ne hij with h' | h'
    · exact Or.inl (second_lt_first h')
    · exact Or.inr (second_lt_first h')
  · exact Or.inl (edge_lt i j)
  · exact Or.inr (edge_lt j i)
  · have hij : i ≠ j := fun he => h (by rw [he])
    have hi := (lower_mem.mp (eligible_mem.mp (second_mem i)).1).1
    have hj := (lower_mem.mp (eligible_mem.mp (second_mem j)).1).1
    change N - first i < N - second j ∨ N - first j < N - second i
    rcases lt_or_gt_of_ne hij with h' | h'
    · exact Or.inr (by have := second_lt_first h'; omega)
    · exact Or.inl (by have := second_lt_first h'; omega)

lemma endpoints {N : ℕ} (e : Edge N) :
    (left e).Prime ∧ (right e).Prime ∧ barrier2Cutoff N < left e ∧ right e < N := by
  obtain ⟨i, b⟩ := e
  obtain ⟨hf, hcut⟩ := eligible_mem.mp (first_mem i)
  obtain ⟨hs, _⟩ := eligible_mem.mp (second_mem i)
  obtain ⟨_, hfp, _, hfr⟩ := lower_mem.mp hf
  obtain ⟨hsN, hsp, hsl, hsr⟩ := lower_mem.mp hs
  cases b
  · exact ⟨hfp, hsp, hcut, hsN⟩
  · change (N - second i).Prime ∧ (N - first i).Prime ∧
      barrier2Cutoff N < N - second i ∧ N - first i < N
    have := first_lt_second i
    have := hfp.pos
    exact ⟨hsr, hfr, by omega, by omega⟩

lemma intervals_disjoint {N : ℕ} {e f : Edge N} (h : e ≠ f) :
    Disjoint (Icc (left e) (right e)) (Icc (left f) (right f)) := by
  rw [Finset.disjoint_left]
  intro n hn hm
  obtain ⟨he, he'⟩ := mem_Icc.mp hn
  obtain ⟨hf, hf'⟩ := mem_Icc.mp hm
  rcases edge_sep h with h' | h' <;> omega

/-- The frozen pairs and the final pair when the eligible list has odd length. -/
def unmatched (N : ℕ) : Finset ℕ :=
  (barrier2LowerPartners N).filter fun p => ¬ ∃ i : Block N, p = first i ∨ p = second i

lemma unmatched_mem {N p : ℕ} : p ∈ unmatched N ↔
    p ∈ barrier2LowerPartners N ∧ ¬ ∃ i : Block N, p = first i ∨ p = second i := by
  simp [unmatched]

private lemma unmatched_rank {N : ℕ} {j : Fin (eligible N).card}
    (hj : (eligible N).orderEmbOfFin rfl j ∈ unmatched N) :
    (j : ℕ) = 2 * blockCount N := by
  have hjN := j.isLt
  have hge : 2 * blockCount N ≤ (j : ℕ) := by
    by_contra! hlt
    let i : Block N := ⟨(j : ℕ) / 2, by omega⟩
    apply (unmatched_mem.mp hj).2
    refine ⟨i, ?_⟩
    have hr : (j : ℕ) = 2 * (i : ℕ) ∨ (j : ℕ) = 2 * (i : ℕ) + 1 := by
      dsimp [i]
      omega
    rcases hr with he | he
    · exact Or.inl (congrArg ((eligible N).orderEmbOfFin rfl) (Fin.ext he : j = firstRank i))
    · exact Or.inr (congrArg ((eligible N).orderEmbOfFin rfl) (Fin.ext he : j = secondRank i))
  unfold blockCount at hge ⊢
  omega

private lemma unmatched_eligible_card (N : ℕ) :
    (unmatched N \ barrier2Frozen N (barrier2Cutoff N)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro p hp q hq
  have hmem : ∀ n ∈ unmatched N \ barrier2Frozen N (barrier2Cutoff N), n ∈ eligible N := by
    intro n hn
    obtain ⟨hn, hnot⟩ := mem_sdiff.mp hn
    have hlo := (unmatched_mem.mp hn).1
    refine eligible_mem.mpr ⟨hlo, lt_of_not_ge fun h => hnot ?_⟩
    exact mem_filter.mpr ⟨hlo, h⟩
  have hp' := hmem p hp
  have hq' := hmem q hq
  rw [← Finset.mem_coe, ← (eligible N).range_orderEmbOfFin rfl] at hp' hq'
  obtain ⟨i, rfl⟩ := hp'
  obtain ⟨j, rfl⟩ := hq'
  have hi := unmatched_rank (mem_sdiff.mp hp).1
  have hj := unmatched_rank (mem_sdiff.mp hq).1
  exact congrArg ((eligible N).orderEmbOfFin rfl) (Fin.ext (hi.trans hj.symm))

def deletedPartners (N : ℕ) : Finset ℕ := (unmatched N).image (N - ·)

lemma deletedPartners_card (N : ℕ) : (deletedPartners N).card ≤ 4 := by
  have h : unmatched N ⊆ barrier2Frozen N (barrier2Cutoff N) ∪
      (unmatched N \ barrier2Frozen N (barrier2Cutoff N)) := by
    intro n hn
    by_cases hm : n ∈ barrier2Frozen N (barrier2Cutoff N)
    · exact mem_union_left _ hm
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hn, hm⟩)
  exact card_image_le.trans ((card_le_card h).trans ((card_union_le _ _).trans
    (add_le_add (barrier2Cutoff_spec N) (unmatched_eligible_card N))))

end Barrier2
end Goldbach
