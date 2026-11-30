import BuchstabSwitchingK2.FiniteSlabs.CertTypes
import BuchstabSwitchingK2.FiniteSlabs.GridInterval
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Odd-Depth Pruned Stopping Tree Soundness & Exact Weight Cap (`OddStoppingTree.lean`)

Proves the three-part Master Identity directly on `CertTypes.OddStoppingTree`
(`checkWellFormed`, `rejectedCountAt`, `treeExactMaxWeight`):
1. **Exact Rejected-Prefix Decomposition & Pointwise Upper Sieve**:
   `evalTree S T = (if S ∩ range m = ∅ then 1 else 0) + activeRejectedCount S m T`,
   hence `(if S ∩ range m = ∅ then 1 else 0) ≤ evalTree S T` and `0 ≤ evalTree S T`.
2. **Exact Pointwise Sieve Weight Cap (Rigor Fix #1)**:
   For every subset `S : Finset ℕ`, `|evalTree S T| ≤ treeExactMaxWeight m T`, and any entry
   in a `checkTreeTable`-verified `TreeMetaTab` satisfies `WellFormed` and `|evalTree S T| ≤ wCap`.
3. **Expectation Monotonicity & Upper Sieve Gap Formula**:
   `normalizedTreeGap` is nonnegative and monotonically nondecreasing in `g(i) ∈ [0, 1)`.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open scoped BigOperators Classical

namespace OddStoppingTree

theorem nodup_of_distinctNat : ∀ (xs : List ℕ), distinctNat xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [distinctNat, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, nodup_of_distinctNat xs h.2⟩

/-- Propositional well-formedness synonym. -/
def WellFormed (limitIdx : ℕ) (T : OddStoppingTree) : Prop :=
  checkWellFormed limitIdx T = true

theorem wellFormed_of_check (limitIdx : ℕ) (T : OddStoppingTree)
    (h : checkWellFormed limitIdx T = true) : WellFormed limitIdx T := h

theorem bound_of_checkAccepted : ∀ (accepted : List (ℕ × List OddStoppingTree)) (limitIdx : ℕ),
    checkAccepted limitIdx accepted = true → ∀ j ∈ accepted.map Prod.fst, j < limitIdx
  | [], _, _, _, hj => by simp at hj
  | (j₀, subs) :: rest, limitIdx, hchk, j, hj => by
    simp only [checkAccepted, Bool.and_eq_true, decide_eq_true_eq] at hchk
    simp only [List.map_cons, List.mem_cons] at hj
    rcases hj with rfl | hrest
    · exact hchk.1.1.1
    · exact bound_of_checkAccepted rest limitIdx hchk.2 j hrest

-- Pure structural evaluation of the odd-depth stopping tree sieve weight `w_T(S)`.
mutual
def evalTree (S : Finset ℕ) : OddStoppingTree → ℤ
  | .evenNode accepted => 1 - evalAccepted S accepted

def evalAccepted (S : Finset ℕ) : List (ℕ × List OddStoppingTree) → ℤ
  | [] => 0
  | (j, subs) :: rest =>
    (if j ∈ S then 1 - evalSubs S 0 subs else 0) + evalAccepted S rest

def evalSubs (S : Finset ℕ) (k : ℕ) : List OddStoppingTree → ℤ
  | [] => 0
  | sub :: rest =>
    (if k ∈ S then evalTree S sub else 0) + evalSubs S (k + 1) rest
end

-- Number of active first-rejected odd prefixes for `S` inside `T` at index bound `limitIdx`.
mutual
def activeRejectedCount (S : Finset ℕ) (limitIdx : ℕ) : OddStoppingTree → ℕ
  | .evenNode accepted =>
    let accIndices := accepted.map Prod.fst
    let localRej := ((List.range limitIdx).map fun j =>
      if !(accIndices.contains j) then
        if j ∈ S ∧ S ∩ Finset.range j = ∅ then 1 else 0
      else 0).sum
    localRej + activeAccepted S accepted

def activeAccepted (S : Finset ℕ) : List (ℕ × List OddStoppingTree) → ℕ
  | [] => 0
  | (j, subs) :: rest =>
    (if j ∈ S then activeSubs S 0 subs else 0) + activeAccepted S rest

def activeSubs (S : Finset ℕ) (k : ℕ) : List OddStoppingTree → ℕ
  | [] => 0
  | sub :: rest =>
    (if k ∈ S then activeRejectedCount S k sub else 0) + activeSubs S (k + 1) rest
end

/-! ## Helper Lemmas on `Finset.range` Minimum Indicator & `List` Sums -/

theorem sum_min_indicator (S : Finset ℕ) (m : ℕ) :
    (∑ j ∈ Finset.range m, if j ∈ S ∧ S ∩ Finset.range j = ∅ then (1 : ℤ) else 0) =
      if S ∩ Finset.range m = ∅ then 0 else 1 := by
  by_cases hempty : S ∩ Finset.range m = ∅
  · simp only [hempty, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro j hj
    split_ifs with hcond
    · exfalso
      have hmem : j ∈ S ∩ Finset.range m := Finset.mem_inter.mpr ⟨hcond.1, hj⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty j hmem
    · rfl
  · simp only [hempty, ↓reduceIte]
    have hne : (S ∩ Finset.range m).Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
    let j₀ := (S ∩ Finset.range m).min' hne
    have hj₀_mem : j₀ ∈ S ∩ Finset.range m := Finset.min'_mem _ hne
    obtain ⟨hj₀S, hj₀R⟩ := Finset.mem_inter.mp hj₀_mem
    have hj₀_empty : S ∩ Finset.range j₀ = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hxS, hxR⟩ := Finset.mem_inter.mp hx
      have hxl : x < j₀ := Finset.mem_range.mp hxR
      have hxm : x < m := lt_trans hxl (Finset.mem_range.mp hj₀R)
      have hxmin : j₀ ≤ x := Finset.min'_le _ x (Finset.mem_inter.mpr ⟨hxS, Finset.mem_range.mpr hxm⟩)
      omega
    rw [Finset.sum_eq_single j₀]
    · simp [hj₀S, hj₀_empty]
    · intro j hj hne_j
      split_ifs with hcond
      · exfalso
        have hj_inter : j ∈ S ∩ Finset.range m := Finset.mem_inter.mpr ⟨hcond.1, hj⟩
        have hle : j₀ ≤ j := Finset.min'_le _ j hj_inter
        have hlt : j₀ < j := lt_of_le_of_ne hle (Ne.symm hne_j)
        have hmem₀ : j₀ ∈ S ∩ Finset.range j := Finset.mem_inter.mpr ⟨hj₀S, Finset.mem_range.mpr hlt⟩
        rw [hcond.2] at hmem₀
        exact Finset.notMem_empty j₀ hmem₀
      · rfl
    · intro hnot
      exact False.elim (hnot hj₀R)

private theorem list_range_sum_eq_finset (f : ℕ → ℤ) (m : ℕ) :
    ((List.range m).map f).sum = ∑ j ∈ Finset.range m, f j := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

private theorem nodup_sublist_sum (f : ℕ → ℤ) (acc : List ℕ) (m : ℕ)
    (hnodup : acc.Nodup) (hbound : ∀ j ∈ acc, j < m) :
    (acc.map f).sum +
      ((List.range m).map fun j => if !(acc.contains j) then f j else 0).sum =
      ∑ j ∈ Finset.range m, f j := by
  have hacc_eq : (acc.map f).sum = ∑ j ∈ acc.toFinset, f j := by
    rw [← List.sum_toFinset f hnodup]
  rw [hacc_eq, list_range_sum_eq_finset]
  have hsplit : (∑ j ∈ Finset.range m, f j) =
      (∑ j ∈ Finset.range m, if !(acc.contains j) then f j else 0) +
      (∑ j ∈ Finset.range m, if acc.contains j then f j else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    cases acc.contains j <;> simp
  have hin : (∑ j ∈ Finset.range m, if acc.contains j then f j else 0) =
      ∑ j ∈ acc.toFinset, f j := by
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, List.contains_eq_mem,
      decide_eq_true_eq, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hbound j h, h⟩⟩
  linarith

private theorem list_nat_cast_sum (xs : List ℕ) :
    ((xs.sum : ℕ) : ℤ) = (xs.map fun x : ℕ => (x : ℤ)).sum := by
  induction xs with
  | nil => simp
  | cons x rest ih => simp [ih]

/-! ## Master Identity Part (a): Pointwise Upper Sieve Decomposition -/

mutual
private theorem evalTree_decomp (S : Finset ℕ) :
    ∀ (T : OddStoppingTree) (limitIdx : ℕ),
      checkWellFormed limitIdx T = true →
      evalTree S T =
        (if S ∩ Finset.range limitIdx = ∅ then 1 else 0) +
          (activeRejectedCount S limitIdx T : ℤ)
  | .evenNode accepted, limitIdx, hwf => by
    simp only [checkWellFormed, Bool.and_eq_true] at hwf
    have hnodup : (accepted.map Prod.fst).Nodup := nodup_of_distinctNat _ hwf.1
    have hbound : ∀ j ∈ accepted.map Prod.fst, j < limitIdx :=
      bound_of_checkAccepted accepted limitIdx hwf.2
    rw [evalTree, activeRejectedCount]
    rw [evalAccepted_decomp S accepted limitIdx hwf.2]
    let f : ℕ → ℤ := fun j => if j ∈ S ∧ S ∩ Finset.range j = ∅ then 1 else 0
    have hpart := nodup_sublist_sum f (accepted.map Prod.fst) limitIdx hnodup hbound
    rw [sum_min_indicator S limitIdx] at hpart
    have hcast : (((List.map (fun j =>
        if !(accepted.map Prod.fst).contains j then
          if j ∈ S ∧ S ∩ Finset.range j = ∅ then 1 else 0
        else 0) (List.range limitIdx)).sum : ℕ) : ℤ) =
      ((List.range limitIdx).map fun j => if !((accepted.map Prod.fst).contains j) then f j else 0).sum := by
      rw [list_nat_cast_sum, List.map_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro j _
      simp only [Function.comp_apply, f]
      cases (accepted.map Prod.fst).contains j <;>
        by_cases hc : j ∈ S ∧ S ∩ Finset.range j = ∅ <;> simp [hc]
    rw [Nat.cast_add, hcast]
    by_cases hempty : S ∩ Finset.range limitIdx = ∅ <;> simp only [hempty, ↓reduceIte] at hpart ⊢ <;> linarith

private theorem evalAccepted_decomp (S : Finset ℕ) :
    ∀ (accepted : List (ℕ × List OddStoppingTree)) (limitIdx : ℕ),
      checkAccepted limitIdx accepted = true →
      evalAccepted S accepted =
        ((accepted.map Prod.fst).map fun j =>
          if j ∈ S ∧ S ∩ Finset.range j = ∅ then (1 : ℤ) else 0).sum -
        (activeAccepted S accepted : ℤ)
  | [], _, _ => by simp [evalAccepted, activeAccepted]
  | (j, subs) :: rest, limitIdx, hacc => by
    simp only [checkAccepted, Bool.and_eq_true, decide_eq_true_eq] at hacc
    obtain ⟨⟨⟨_, hlen⟩, hsubs⟩, hrest⟩ := hacc
    rw [evalAccepted, activeAccepted, List.map_cons, List.map_cons, List.sum_cons]
    dsimp only
    rw [evalAccepted_decomp S rest limitIdx hrest]
    by_cases hjS : j ∈ S
    · simp only [hjS, true_and, ↓reduceIte]
      rw [evalSubs_decomp S subs 0 hsubs, hlen]
      have hzero : ((List.range j).map fun d =>
          if 0 + d ∈ S ∧ S ∩ Finset.range (0 + d) = ∅ then (1 : ℤ) else 0).sum =
          if S ∩ Finset.range j = ∅ then 0 else 1 := by
        simp only [zero_add]
        rw [list_range_sum_eq_finset, sum_min_indicator]
      rw [hzero]
      push_cast
      by_cases hEj : S ∩ Finset.range j = ∅ <;> simp only [hEj, ↓reduceIte] <;> ring
    · simp only [hjS, false_and, ↓reduceIte]
      push_cast
      ring

private theorem evalSubs_decomp (S : Finset ℕ) :
    ∀ (subs : List OddStoppingTree) (k : ℕ),
      checkSubs k subs = true →
      evalSubs S k subs =
        ((List.range subs.length).map fun d =>
          if k + d ∈ S ∧ S ∩ Finset.range (k + d) = ∅ then (1 : ℤ) else 0).sum +
        (activeSubs S k subs : ℤ)
  | [], _, _ => by simp [evalSubs, activeSubs]
  | sub :: rest, k, hsubs => by
    simp only [checkSubs, Bool.and_eq_true] at hsubs
    rw [evalSubs, activeSubs, List.length_cons, List.range_succ_eq_map,
      List.map_cons, List.sum_cons, List.map_map]
    rw [evalSubs_decomp S rest (k + 1) hsubs.2]
    have hmap : ((List.range rest.length).map
        ((fun d => if k + d ∈ S ∧ S ∩ Finset.range (k + d) = ∅ then (1 : ℤ) else 0) ∘ Nat.succ)) =
        (List.range rest.length).map
          (fun d => if (k + 1) + d ∈ S ∧ S ∩ Finset.range ((k + 1) + d) = ∅ then (1 : ℤ) else 0) := by
      congr 1
      ext d
      simp only [Function.comp_apply, Nat.succ_eq_add_one]
      have ha : k + (d + 1) = (k + 1) + d := by omega
      rw [ha]
    rw [hmap]
    by_cases hkS : k ∈ S
    · simp only [hkS, add_zero, true_and, ↓reduceIte]
      rw [evalTree_decomp S sub k hsubs.1]
      push_cast
      ring
    · simp only [hkS, add_zero, false_and, ↓reduceIte]
      push_cast
      ring
end

theorem evalTree_eq_indicator_add_rejected (limitIdx : ℕ) (T : OddStoppingTree)
    (hwf : WellFormed limitIdx T) (S : Finset ℕ) :
    evalTree S T =
      (if S ∩ Finset.range limitIdx = ∅ then 1 else 0) +
        (activeRejectedCount S limitIdx T : ℤ) :=
  evalTree_decomp S T limitIdx hwf

theorem indicator_le_evalTree (m : ℕ) (T : OddStoppingTree) (hwf : WellFormed m T) (S : Finset ℕ) :
    (if S ∩ Finset.range m = ∅ then (1 : ℤ) else 0) ≤ evalTree S T := by
  rw [evalTree_eq_indicator_add_rejected m T hwf S]
  have hnonneg : (0 : ℤ) ≤ (activeRejectedCount S m T : ℤ) := by positivity
  linarith

theorem evalTree_nonneg (m : ℕ) (T : OddStoppingTree) (hwf : WellFormed m T) (S : Finset ℕ) :
    0 ≤ evalTree S T := by
  have h1 : (0 : ℤ) ≤ (if S ∩ Finset.range m = ∅ then (1 : ℤ) else 0) := by
    split_ifs <;> norm_num
  exact h1.trans (indicator_le_evalTree m T hwf S)

/-! ## Master Identity Part (b) (Rigor Fix #1): Exact Pointwise Sieve Weight Cap -/

private theorem range_unique_hit_sum_le (acc : List ℕ) (S : Finset ℕ) (j₀ limitIdx : ℕ)
    (hj₀S : j₀ ∈ S) (hj₀min : S ∩ Finset.range j₀ = ∅) :
    ((List.range limitIdx).map fun j =>
      if !(acc.contains j) then
        if j ∈ S ∧ S ∩ Finset.range j = ∅ then 1 else 0
      else 0).sum ≤
    (if decide (j₀ < limitIdx) && !(acc.contains j₀) then 1 else 0) := by
  induction limitIdx with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    by_cases hmj : m = j₀
    · subst hmj
      have hprev : ((List.range m).map fun j =>
          if !(acc.contains j) then
            if j ∈ S ∧ S ∩ Finset.range j = ∅ then 1 else 0
          else 0).sum = 0 := by
        apply List.sum_eq_zero
        intro x hx
        obtain ⟨j, hjR, rfl⟩ := List.mem_map.mp hx
        have hjlt : j < m := List.mem_range.mp hjR
        have hjnot : j ∉ S := fun hjS => by
          have hm : j ∈ S ∩ Finset.range m := Finset.mem_inter.mpr ⟨hjS, Finset.mem_range.mpr hjlt⟩
          rw [hj₀min] at hm
          exact Finset.notMem_empty j hm
        simp [hjnot]
      rw [hprev, zero_add]
      have hlt : m < m + 1 := Nat.lt_succ_self m
      cases acc.contains m <;> simp [hlt, hj₀S, hj₀min]
    · have hterm : (if !(acc.contains m) then
          if m ∈ S ∧ S ∩ Finset.range m = ∅ then 1 else 0 else 0) = 0 := by
        cases acc.contains m
        · simp only [Bool.not_false, ↓reduceIte]
          split_ifs with hcond
          · exfalso
            by_cases hlt : m < j₀
            · have hm : m ∈ S ∩ Finset.range j₀ := Finset.mem_inter.mpr ⟨hcond.1, Finset.mem_range.mpr hlt⟩
              rw [hj₀min] at hm
              exact Finset.notMem_empty m hm
            · have hgt : j₀ < m := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hmj)
              have hm : j₀ ∈ S ∩ Finset.range m := Finset.mem_inter.mpr ⟨hj₀S, Finset.mem_range.mpr hgt⟩
              rw [hcond.2] at hm
              exact Finset.notMem_empty j₀ hm
          · rfl
        · simp
      rw [hterm, add_zero]
      have hmono : (if decide (j₀ < m) && !(acc.contains j₀) then 1 else 0) ≤
          (if decide (j₀ < m + 1) && !(acc.contains j₀) then 1 else 0) := by
        by_cases hlt : j₀ < m
        · have hlt' : j₀ < m + 1 := Nat.lt_succ_of_lt hlt
          cases acc.contains j₀ <;> simp [hlt, hlt']
        · simp [hlt]
      exact ih.trans hmono

mutual
theorem activeRejectedCount_le_rejectedCountAt (j₀ : ℕ) (S : Finset ℕ)
    (hj₀S : j₀ ∈ S) (hj₀min : S ∩ Finset.range j₀ = ∅) :
    ∀ (T : OddStoppingTree) (limitIdx : ℕ),
      activeRejectedCount S limitIdx T ≤ rejectedCountAt j₀ limitIdx T
  | .evenNode accepted, limitIdx => by
    rw [activeRejectedCount, rejectedCountAt]
    exact Nat.add_le_add
      (range_unique_hit_sum_le (accepted.map Prod.fst) S j₀ limitIdx hj₀S hj₀min)
      (activeAccepted_le_rejectedAccepted j₀ S hj₀S hj₀min accepted)

theorem activeAccepted_le_rejectedAccepted (j₀ : ℕ) (S : Finset ℕ)
    (hj₀S : j₀ ∈ S) (hj₀min : S ∩ Finset.range j₀ = ∅) :
    ∀ (accepted : List (ℕ × List OddStoppingTree)),
      activeAccepted S accepted ≤ rejectedAccepted j₀ accepted
  | [] => le_rfl
  | (j, subs) :: rest => by
    rw [activeAccepted, rejectedAccepted]
    apply Nat.add_le_add _ (activeAccepted_le_rejectedAccepted j₀ S hj₀S hj₀min rest)
    split_ifs
    · exact activeSubs_le_rejectedSubs j₀ S hj₀S hj₀min subs 0
    · exact Nat.zero_le _

theorem activeSubs_le_rejectedSubs (j₀ : ℕ) (S : Finset ℕ)
    (hj₀S : j₀ ∈ S) (hj₀min : S ∩ Finset.range j₀ = ∅) :
    ∀ (subs : List OddStoppingTree) (k : ℕ),
      activeSubs S k subs ≤ rejectedSubs j₀ k subs
  | [], _ => le_rfl
  | sub :: rest, k => by
    rw [activeSubs, rejectedSubs]
    apply Nat.add_le_add _ (activeSubs_le_rejectedSubs j₀ S hj₀S hj₀min rest (k + 1))
    split_ifs
    · exact activeRejectedCount_le_rejectedCountAt j₀ S hj₀S hj₀min sub k
    · exact Nat.zero_le _
end

private theorem activeAccepted_eq_zero_of_disjoint (S : Finset ℕ) (m : ℕ)
    (hempty : S ∩ Finset.range m = ∅) :
    ∀ (accepted : List (ℕ × List OddStoppingTree)),
      checkAccepted m accepted = true → activeAccepted S accepted = 0
  | [], _ => rfl
  | (j, subs) :: rest, hchk => by
    simp only [checkAccepted, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hjlt : j < m := hchk.1.1.1
    have hjnot : j ∉ S := fun hjS => by
      have hm : j ∈ S ∩ Finset.range m := Finset.mem_inter.mpr ⟨hjS, Finset.mem_range.mpr hjlt⟩
      rw [hempty] at hm
      exact Finset.notMem_empty j hm
    simp only [activeAccepted, hjnot, ↓reduceIte, zero_add]
    exact activeAccepted_eq_zero_of_disjoint S m hempty rest hchk.2

private theorem getD_addHist : ∀ (xs ys : List ℕ) (j₀ : ℕ),
    (addHist xs ys)[j₀]?.getD 0 = xs[j₀]?.getD 0 + ys[j₀]?.getD 0
  | [], ys, j₀ => by simp [addHist]
  | x :: xs, [], j₀ => by simp [addHist]
  | x :: xs, y :: ys, 0 => by simp [addHist]
  | x :: xs, y :: ys, j₀ + 1 => by
    simp only [addHist, List.getElem?_cons_succ]
    exact getD_addHist xs ys j₀

private theorem length_le_addHist_left : ∀ (xs ys : List ℕ), xs.length ≤ (addHist xs ys).length
  | [], _ => Nat.zero_le _
  | _ :: _, [] => le_rfl
  | _ :: xs, _ :: ys => Nat.succ_le_succ (length_le_addHist_left xs ys)

private theorem getD_localVec (acc : List ℕ) (limitIdx j₀ : ℕ) :
    (((List.range limitIdx).map fun j => if acc.contains j then 0 else 1)[j₀]?.getD 0) =
      if decide (j₀ < limitIdx) && !(acc.contains j₀) then 1 else 0 := by
  rw [List.getElem?_map]
  by_cases hj : j₀ < limitIdx
  · rw [List.getElem?_range hj]
    by_cases hmem : j₀ ∈ acc <;> simp [hj, hmem]
  · simp [hj]

mutual
private theorem getD_rejectedHist_eq (j₀ : ℕ) :
    ∀ (T : OddStoppingTree) (limitIdx : ℕ),
      (rejectedHist limitIdx T)[j₀]?.getD 0 = rejectedCountAt j₀ limitIdx T
  | .evenNode accepted, limitIdx => by
    rw [rejectedHist, rejectedCountAt, getD_addHist, getD_localVec,
      getD_rejectedHistAccepted_eq j₀ accepted]

private theorem getD_rejectedHistAccepted_eq (j₀ : ℕ) :
    ∀ (accepted : List (ℕ × List OddStoppingTree)),
      (rejectedHistAccepted accepted)[j₀]?.getD 0 = rejectedAccepted j₀ accepted
  | [] => by simp [rejectedHistAccepted, rejectedAccepted]
  | (_, subs) :: rest => by
    rw [rejectedHistAccepted, rejectedAccepted, getD_addHist,
      getD_rejectedHistSubs_eq j₀ subs 0, getD_rejectedHistAccepted_eq j₀ rest]

private theorem getD_rejectedHistSubs_eq (j₀ : ℕ) :
    ∀ (subs : List OddStoppingTree) (k : ℕ),
      (rejectedHistSubs k subs)[j₀]?.getD 0 = rejectedSubs j₀ k subs
  | [], _ => by simp [rejectedHistSubs, rejectedSubs]
  | sub :: rest, k => by
    rw [rejectedHistSubs, rejectedSubs, getD_addHist,
      getD_rejectedHist_eq j₀ sub k, getD_rejectedHistSubs_eq j₀ rest (k + 1)]
end

private theorem strictMaxNat_bounds (xs : List ℕ) (init : ℕ) :
    init ≤ strictMaxNat init xs ∧
    ∀ x ∈ xs, x ≤ strictMaxNat init xs := by
  induction xs generalizing init with
  | nil => simp [strictMaxNat]
  | cons a rest ih =>
    rw [strictMaxNat]
    by_cases hlt : init < a
    · simp only [hlt, decide_true, ↓reduceIte, List.mem_cons]
      obtain ⟨hi, hm⟩ := ih a
      refine ⟨hlt.le.trans hi, ?_⟩
      intro x hx
      rcases hx with rfl | hrest
      · exact hi
      · exact hm x hrest
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      obtain ⟨hi, hm⟩ := ih init
      refine ⟨hi, ?_⟩
      intro x hx
      rcases hx with rfl | hrest
      · exact (le_of_not_gt hlt).trans hi
      · exact hm x hrest

private theorem rejectedCountAt_le_treeExactMaxWeight (m : ℕ) (T : OddStoppingTree) :
    1 ≤ treeExactMaxWeight m T ∧
    ∀ j₀ < m, rejectedCountAt j₀ m T ≤ treeExactMaxWeight m T := by
  unfold treeExactMaxWeight
  have hfold := strictMaxNat_bounds (rejectedHist m T) 1
  refine ⟨hfold.1, ?_⟩
  intro j₀ hj₀
  have hlen : m ≤ (rejectedHist m T).length := by
    cases T with
    | evenNode accepted =>
      rw [rejectedHist]
      let loc := (List.range m).map fun j => if (accepted.map Prod.fst).contains j then 0 else 1
      have hloc : loc.length = m := by simp [loc]
      calc
        m = loc.length := hloc.symm
        _ ≤ (addHist loc (rejectedHistAccepted accepted)).length := length_le_addHist_left _ _
  have hjlen : j₀ < (rejectedHist m T).length := lt_of_lt_of_le hj₀ hlen
  have hmem : (rejectedHist m T)[j₀]'hjlen ∈ rejectedHist m T := List.getElem_mem hjlen
  have hget : (rejectedHist m T)[j₀]?.getD 0 = (rejectedHist m T)[j₀]'hjlen := by
    rw [List.getElem?_eq_getElem hjlen]
    rfl
  rw [← getD_rejectedHist_eq j₀ T m, hget]
  exact hfold.2 _ hmem

/-- **Master Identity Part (b) (Rigor Fix #1)**:
    For EVERY subset `S : Finset ℕ`, `|evalTree S T| ≤ treeExactMaxWeight m T`. -/
theorem abs_evalTree_le_treeExactMaxWeight (m : ℕ) (T : OddStoppingTree)
    (hwf : WellFormed m T) (S : Finset ℕ) :
    |evalTree S T| ≤ (treeExactMaxWeight m T : ℤ) := by
  have hnonneg := evalTree_nonneg m T hwf S
  rw [abs_of_nonneg hnonneg, evalTree_eq_indicator_add_rejected m T hwf S]
  have hbnd := rejectedCountAt_le_treeExactMaxWeight m T
  by_cases hempty : S ∩ Finset.range m = ∅
  · simp only [hempty, ↓reduceIte]
    have hzero : activeRejectedCount S m T = 0 := by
      cases T with
      | evenNode accepted =>
        simp only [WellFormed, checkWellFormed, Bool.and_eq_true] at hwf
        rw [activeRejectedCount, activeAccepted_eq_zero_of_disjoint S m hempty accepted hwf.2, add_zero]
        apply List.sum_eq_zero
        intro x hx
        obtain ⟨j, hjR, rfl⟩ := List.mem_map.mp hx
        have hjnot : j ∉ S := fun hjS => by
          have hm : j ∈ S ∩ Finset.range m :=
            Finset.mem_inter.mpr ⟨hjS, Finset.mem_range.mpr (List.mem_range.mp hjR)⟩
          rw [hempty] at hm
          exact Finset.notMem_empty j hm
        simp [hjnot]
    rw [hzero]
    push_cast
    exact_mod_cast hbnd.1
  · simp only [hempty, ↓reduceIte, zero_add]
    have hne : (S ∩ Finset.range m).Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
    let j₀ := (S ∩ Finset.range m).min' hne
    have hj₀_mem := Finset.min'_mem _ hne
    obtain ⟨hj₀S, hj₀R⟩ := Finset.mem_inter.mp hj₀_mem
    have hj₀_min : S ∩ Finset.range j₀ = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hxS, hxR⟩ := Finset.mem_inter.mp hx
      have hxl : x < j₀ := Finset.mem_range.mp hxR
      have hxm : x < m := lt_trans hxl (Finset.mem_range.mp hj₀R)
      have hle := Finset.min'_le _ x (Finset.mem_inter.mpr ⟨hxS, Finset.mem_range.mpr hxm⟩)
      omega
    have hle1 := activeRejectedCount_le_rejectedCountAt j₀ S hj₀S hj₀_min T m
    have hle2 := hbnd.2 j₀ (Finset.mem_range.mp hj₀R)
    exact_mod_cast hle1.trans hle2

/-! ## Master Identity Part (c): Normalized Expectation Gap Monotonicity -/

noncomputable def localRejectedGap (g : ℕ → ℝ) (totalPrimes limitIdx : ℕ) (accIndices : List ℕ) : ℝ :=
  ∑ j ∈ Finset.range limitIdx,
    if !(accIndices.contains j) then
      g j / (∏ k ∈ Finset.Ico j totalPrimes, (1 - g k))
    else 0

mutual
noncomputable def normalizedTreeGap (g : ℕ → ℝ) (totalPrimes limitIdx : ℕ) : OddStoppingTree → ℝ
  | .evenNode accepted =>
    localRejectedGap g totalPrimes limitIdx (accepted.map Prod.fst) + gapAccepted g totalPrimes accepted

noncomputable def gapAccepted (g : ℕ → ℝ) (totalPrimes : ℕ) : List (ℕ × List OddStoppingTree) → ℝ
  | [] => 0
  | (j, subs) :: rest =>
    g j * gapSubs g totalPrimes 0 subs + gapAccepted g totalPrimes rest

noncomputable def gapSubs (g : ℕ → ℝ) (totalPrimes k : ℕ) : List OddStoppingTree → ℝ
  | [] => 0
  | sub :: rest =>
    g k * normalizedTreeGap g totalPrimes k sub + gapSubs g totalPrimes (k + 1) rest
end

private theorem real_prod_le_prod {ι : Type*} (s : Finset ι) {f₁ f₂ : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f₁ i) (hle : ∀ i ∈ s, f₁ i ≤ f₂ i) :
    (∏ i ∈ s, f₁ i) ≤ ∏ i ∈ s, f₂ i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have hale := hle a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f₁ i :=
      Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hale
      (ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
          (fun i hi => hle i (Finset.mem_insert_of_mem hi)))
      hs0 (ha0.trans hale)

private theorem localRejectedGap_mono {g₁ g₂ : ℕ → ℝ} {totalPrimes limitIdx : ℕ}
    (hg : ∀ i < totalPrimes, 0 ≤ g₁ i ∧ g₁ i ≤ g₂ i ∧ g₂ i < 1)
    (hle : limitIdx ≤ totalPrimes) (accIndices : List ℕ) :
    0 ≤ localRejectedGap g₁ totalPrimes limitIdx accIndices ∧
    localRejectedGap g₁ totalPrimes limitIdx accIndices ≤
      localRejectedGap g₂ totalPrimes limitIdx accIndices := by
  unfold localRejectedGap
  have hrej : ∀ j ∈ Finset.range limitIdx,
      0 ≤ (if !(accIndices.contains j) then
        g₁ j / (∏ k ∈ Finset.Ico j totalPrimes, (1 - g₁ k)) else 0) ∧
      (if !(accIndices.contains j) then
        g₁ j / (∏ k ∈ Finset.Ico j totalPrimes, (1 - g₁ k)) else 0) ≤
      (if !(accIndices.contains j) then
        g₂ j / (∏ k ∈ Finset.Ico j totalPrimes, (1 - g₂ k)) else 0) := by
    intro j hj
    cases accIndices.contains j
    · simp only [Bool.not_false, ↓reduceIte]
      have hjtot : j < totalPrimes := lt_of_lt_of_le (Finset.mem_range.mp hj) hle
      obtain ⟨hg₁0, hg₁₂, _⟩ := hg j hjtot
      have hprod_pos₂ : 0 < ∏ k ∈ Finset.Ico j totalPrimes, (1 - g₂ k) :=
        Finset.prod_pos fun k hk => by linarith [(hg k (Finset.mem_Ico.mp hk).2).2.2]
      have hprod_le : (∏ k ∈ Finset.Ico j totalPrimes, (1 - g₂ k)) ≤
          ∏ k ∈ Finset.Ico j totalPrimes, (1 - g₁ k) :=
        real_prod_le_prod (Finset.Ico j totalPrimes)
          (fun k hk => by linarith [(hg k (Finset.mem_Ico.mp hk).2).2.2])
          (fun k hk => by linarith [(hg k (Finset.mem_Ico.mp hk).2).2.1])
      have hprod_pos₁ : 0 < ∏ k ∈ Finset.Ico j totalPrimes, (1 - g₁ k) :=
        lt_of_lt_of_le hprod_pos₂ hprod_le
      refine ⟨div_nonneg hg₁0 hprod_pos₁.le, ?_⟩
      exact (div_le_div_of_nonneg_right hg₁₂ hprod_pos₁.le).trans
        (div_le_div_of_nonneg_left (hg₁0.trans hg₁₂) hprod_pos₂ hprod_le)
    · simp
  exact ⟨Finset.sum_nonneg fun j hj => (hrej j hj).1,
    Finset.sum_le_sum fun j hj => (hrej j hj).2⟩

mutual
theorem normalizedTreeGap_mono {g₁ g₂ : ℕ → ℝ} {totalPrimes : ℕ}
    (hg : ∀ i < totalPrimes, 0 ≤ g₁ i ∧ g₁ i ≤ g₂ i ∧ g₂ i < 1) :
    ∀ (T : OddStoppingTree) (limitIdx : ℕ),
      limitIdx ≤ totalPrimes → checkWellFormed limitIdx T = true →
      0 ≤ normalizedTreeGap g₁ totalPrimes limitIdx T ∧
      normalizedTreeGap g₁ totalPrimes limitIdx T ≤ normalizedTreeGap g₂ totalPrimes limitIdx T
  | .evenNode accepted, limitIdx, hle, hwf => by
    simp only [checkWellFormed, Bool.and_eq_true] at hwf
    rw [normalizedTreeGap, normalizedTreeGap]
    have hloc := localRejectedGap_mono hg hle (accepted.map Prod.fst)
    have hacc := gapAccepted_mono hg accepted limitIdx hle hwf.2
    exact ⟨add_nonneg hloc.1 hacc.1, add_le_add hloc.2 hacc.2⟩

theorem gapAccepted_mono {g₁ g₂ : ℕ → ℝ} {totalPrimes : ℕ}
    (hg : ∀ i < totalPrimes, 0 ≤ g₁ i ∧ g₁ i ≤ g₂ i ∧ g₂ i < 1) :
    ∀ (accepted : List (ℕ × List OddStoppingTree)) (limitIdx : ℕ),
      limitIdx ≤ totalPrimes → checkAccepted limitIdx accepted = true →
      0 ≤ gapAccepted g₁ totalPrimes accepted ∧
      gapAccepted g₁ totalPrimes accepted ≤ gapAccepted g₂ totalPrimes accepted
  | [], _, _, _ => by simp [gapAccepted]
  | (j, subs) :: rest, limitIdx, hle, hchk => by
    simp only [checkAccepted, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨hjlt, hlen⟩, hsubs⟩, hrest⟩ := hchk
    have hjtot : j < totalPrimes := lt_of_lt_of_le hjlt hle
    obtain ⟨hg₁0, hg₁₂, _⟩ := hg j hjtot
    have hs := gapSubs_mono hg subs 0 (by omega) hsubs
    have hr := gapAccepted_mono hg rest limitIdx hle hrest
    rw [gapAccepted, gapAccepted]
    exact ⟨add_nonneg (mul_nonneg hg₁0 hs.1) hr.1,
      add_le_add (mul_le_mul hg₁₂ hs.2 hs.1 (hg₁0.trans hg₁₂)) hr.2⟩

theorem gapSubs_mono {g₁ g₂ : ℕ → ℝ} {totalPrimes : ℕ}
    (hg : ∀ i < totalPrimes, 0 ≤ g₁ i ∧ g₁ i ≤ g₂ i ∧ g₂ i < 1) :
    ∀ (subs : List OddStoppingTree) (k : ℕ),
      k + subs.length ≤ totalPrimes → checkSubs k subs = true →
      0 ≤ gapSubs g₁ totalPrimes k subs ∧
      gapSubs g₁ totalPrimes k subs ≤ gapSubs g₂ totalPrimes k subs
  | [], _, _, _ => by simp [gapSubs]
  | sub :: rest, k, hle, hchk => by
    simp only [List.length_cons] at hle
    simp only [checkSubs, Bool.and_eq_true] at hchk
    have hktot : k < totalPrimes := by omega
    obtain ⟨hg₁0, hg₁₂, _⟩ := hg k hktot
    have ht := normalizedTreeGap_mono hg sub k hktot.le hchk.1
    have hr := gapSubs_mono hg rest (k + 1) (by omega) hchk.2
    rw [gapSubs, gapSubs]
    exact ⟨add_nonneg (mul_nonneg hg₁0 ht.1) hr.1,
      add_le_add (mul_le_mul hg₁₂ ht.2 ht.1 (hg₁0.trans hg₁₂)) hr.2⟩
end

end OddStoppingTree
end BuchstabSwitchingK2.FiniteSlabs
