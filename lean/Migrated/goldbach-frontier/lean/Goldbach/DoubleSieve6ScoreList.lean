import Goldbach.DoubleSieve6Score

/-! Enumerate each group once as a list before folding the score numerators. -/

namespace Goldbach.DS6.Finite

open Finset
open DS5Score (Lanes)

private def armLists {k : ℕ} (i : Fin k) : List (List (Fin k)) :=
  (DS5Score.groups k).filter (fun s => decide (i ∉ s ∧ s.length + 1 < k))

private theorem armLists_toFinset {k : ℕ} (i : Fin k) :
    ((armLists i).map List.toFinset).toFinset = sides i := by
  have hk : 0 < k := Nat.zero_lt_of_lt i.isLt
  have hCard : (univ.erase i : Finset (Fin k)).card = k - 1 := by simp
  ext s
  simp only [List.mem_toFinset, List.mem_map, armLists, List.mem_filter, decide_eq_true_eq,
    sides, mem_filter, mem_powerset]
  constructor
  · rintro ⟨l, ⟨hl, hnot, hsize⟩, rfl⟩
    have hcard := List.toFinset_card_of_nodup (DS5Score.group_nodup hl)
    have hnonempty : 0 < l.length := ((List.mem_filter.mp hl).2 |> of_decide_eq_true).1
    refine ⟨?_, card_pos.mp (by simpa only [hcard] using hnonempty), ?_⟩
    · intro j hj
      exact mem_erase.mpr ⟨fun h => hnot (h ▸ List.mem_toFinset.mp hj), mem_univ j⟩
    · intro he
      rw [he, hCard] at hcard
      omega
  · rintro ⟨hsub, hnonempty, hne⟩
    have hi : i ∉ s := fun h => notMem_erase i univ (hsub h)
    have hproper : s ∈ DS5Plan.properGroups := by
      simp only [DS5Plan.properGroups, mem_filter, mem_powerset, subset_univ, true_and]
      exact ⟨hnonempty, fun h => hi (h ▸ mem_univ i)⟩
    rw [← DS5Score.groups_toFinset k, List.mem_toFinset, List.mem_map] at hproper
    obtain ⟨l, hl, rfl⟩ := hproper
    have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
    rw [List.toFinset_card_of_nodup (DS5Score.group_nodup hl), hCard] at hlt
    exact ⟨l, ⟨hl, fun h => hi (List.mem_toFinset.mpr h), by omega⟩, rfl⟩

private theorem sumLanes_list {α : Type} [DecidableEq α] (xs : List α) (f : α → Lanes)
    (hx : xs.Nodup) : Lanes.sum (xs.map f) = sumLanes xs.toFinset f := by
  have h (ys : List Lanes) : Lanes.sum ys = ⟨(ys.map Lanes.pos).sum, (ys.map Lanes.neg).sum⟩ := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      change y.add (Lanes.sum ys) = _
      rw [ih]
      simp [Lanes.add]
  rw [h, sumLanes]
  simp only [List.map_map, Function.comp_def, ← List.sum_toFinset _ hx]

private def typeIEntry {k : ℕ} (g : Grid) (D : NatTable) (below : Finset (Fin k) → ℕ → Bool)
    (cell : Fin k → ℕ) (s : Finset (Fin k)) : Lanes :=
  if below s g.typeILimit then
    let aggregate := if s.card = 1 ∨ g.aggregateKnots = [] then none
      else some (binCode (below s) g.aggregateKnots)
    D.coeff (.typeI (cellList s cell) aggregate)
  else ⟨0, 0⟩

def evalLists {k : ℕ} (g : Grid) (D : NatTable) (below : Finset (Fin k) → ℕ → Bool) : Lanes :=
  let cell := fun i => binCode (below {i}) g.primeKnots - 1
  let groups := (DS5Score.groups k).map List.toFinset
  let marked := (List.finRange k).filter (fun i => below {i} g.shortLimit)
  let old := Lanes.sum (groups.map (typeIEntry g D below cell))
  let full := Lanes.sum (marked.map fun i => (D.coeff (.full (cell i))).scale (armLists i).length)
  let split := Lanes.sum (marked.map fun i => Lanes.sum ((armLists i).map fun s => splitTerm g D below (cell i) i s.toFinset))
  (((D.coeff .constant).add old).add full |>.scale 2).add split

theorem evalLists_eq {k : ℕ} (g : Grid) (D : NatTable) (below : Finset (Fin k) → ℕ → Bool) :
    evalLists g D below = eval g D below := by
  let cell := fun i => binCode (below {i}) g.primeKnots - 1
  let groups := (DS5Score.groups k).map List.toFinset
  let marked := (List.finRange k).filter (fun i => below {i} g.shortLimit)
  have hm : marked.toFinset = univ.filter (fun i => below {i} g.shortLimit) := by
    ext i
    simp [marked]
  have hnm : marked.Nodup := (List.nodup_finRange k).filter _
  have hng : groups.Nodup :=
    (DS5Score.groups_nodup k).map_on fun _ hs _ ht => DS5Score.group_toFinset_inj hs ht
  have hna (i : Fin k) : ((armLists i).map List.toFinset).Nodup :=
    ((DS5Score.groups_nodup k).filter _).map_on fun _ hs _ ht =>
      DS5Score.group_toFinset_inj (List.mem_filter.mp hs).1 (List.mem_filter.mp ht).1
  have hcount (i : Fin k) : (armLists i).length = (sides i).card := by
    rw [← armLists_toFinset, List.toFinset_card_of_nodup (hna i), List.length_map]
  have hOld : Lanes.sum (groups.map (typeIEntry g D below cell)) =
      sumLanes DS5Plan.properGroups (typeIEntry g D below cell) := by
    rw [sumLanes_list _ _ hng, DS5Score.groups_toFinset]
  have hFull : Lanes.sum (marked.map fun i => (D.coeff (.full (cell i))).scale (armLists i).length) =
      sumLanes marked.toFinset (fun i => (D.coeff (.full (cell i))).scale (sides i).card) := by
    rw [sumLanes_list _ _ hnm]
    simp only [hcount]
  have hSplit (i : Fin k) : Lanes.sum ((armLists i).map fun s => splitTerm g D below (cell i) i s.toFinset) =
      sumLanes (sides i) (splitTerm g D below (cell i) i) := by
    have h := sumLanes_list ((armLists i).map List.toFinset) (splitTerm g D below (cell i) i) (hna i)
    simpa only [List.map_map, Function.comp_def, armLists_toFinset] using h
  have hAll : Lanes.sum (marked.map fun i => Lanes.sum ((armLists i).map fun s => splitTerm g D below (cell i) i s.toFinset)) =
      sumLanes marked.toFinset (fun i => sumLanes (sides i) (splitTerm g D below (cell i) i)) := by
    rw [sumLanes_list _ _ hnm]
    simp only [hSplit]
  dsimp only [evalLists, eval]
  rw [hOld, hFull, hAll, hm] <;> rfl

def Point.belowList {k : ℕ} (p : Point k) (s : List (Fin k)) (wall : ℕ) : Bool :=
  decide ((s.map p.num).sum < wall * p.den)

private theorem Point.belowList_eq {k : ℕ} (p : Point k) {s : List (Fin k)} (hs : s.Nodup) :
    p.belowList s = p.below s.toFinset := by
  funext wall
  simp only [Point.belowList, Point.below, List.sum_toFinset p.num hs]

private theorem cells_of_list {k : ℕ} {s : List (Fin k)} (hs : s.Nodup) (cell : Fin k → ℕ) :
    (s.map cell).insertionSort (· ≤ ·) = cellList s.toFinset cell := by
  unfold cellList
  have he : s.Perm ((List.finRange k).filter fun i => i ∈ s.toFinset) := by
    apply List.perm_of_nodup_nodup_toFinset_eq hs ((List.nodup_finRange k).filter _)
    ext i
    simp
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·))
  · exact List.pairwise_insertionSort _ _
  · exact List.pairwise_insertionSort _ _
  · exact (List.perm_insertionSort _ _).trans ((he.map _).trans (List.perm_insertionSort _ _).symm)

private theorem rest_of_list {k : ℕ} (i : Fin k) (s : List (Fin k)) :
    (DS5Score.rest i s).toFinset = univ.erase i \ s.toFinset := by
  ext j
  simp [DS5Score.rest]

private def pointTypeIEntry {k : ℕ} (g : Grid) (D : NatTable) (p : Point k)
    (cell : Fin k → ℕ) (s : List (Fin k)) : Lanes :=
  if p.belowList s g.typeILimit then
    let aggregate := if s.length = 1 ∨ g.aggregateKnots = [] then none
      else some (binCode (p.belowList s) g.aggregateKnots)
    D.coeff (.typeI ((s.map cell).insertionSort (· ≤ ·)) aggregate)
  else ⟨0, 0⟩

private theorem pointTypeIEntry_eq {k : ℕ} (g : Grid) (D : NatTable) (p : Point k) (c : Fin k → ℕ)
    {s : List (Fin k)} (hs : s.Nodup) :
    pointTypeIEntry g D p c s = typeIEntry g D p.below c s.toFinset := by
  simp only [pointTypeIEntry, typeIEntry, p.belowList_eq hs, cells_of_list hs, List.toFinset_card_of_nodup hs]

private def pointSplitEntry {k : ℕ} (g : Grid) (D : NatTable) (p : Point k)
    (cell : ℕ) (i : Fin k) (s : List (Fin k)) : Lanes :=
  let a := binCode (p.belowList s) g.sideKnots
  let b := binCode (p.belowList (DS5Score.rest i s)) g.sideKnots
  (D.coeff (.split cell (min a b) none)).add (D.coeff (.split cell (min a b) (some (max a b))))

private theorem pointSplitEntry_eq {k : ℕ} (g : Grid) (D : NatTable) (p : Point k) (cell : ℕ) (i : Fin k)
    {s : List (Fin k)} (hs : s.Nodup) :
    pointSplitEntry g D p cell i s = splitTerm g D p.below cell i s.toFinset := by
  have hr : (DS5Score.rest i s).Nodup := (List.nodup_finRange k).filter _
  simp only [pointSplitEntry, splitTerm, p.belowList_eq hs, p.belowList_eq hr, rest_of_list]

/-- At an integer sample, sum its coordinates directly over the DS5 lists.
The split terms can use a separately verified projection of the table. -/
def evalPointWithSplitTable {k : ℕ} (g : Grid) (D J : NatTable) (p : Point k) : Lanes :=
  let cell := fun i => binCode (p.belowList [i]) g.primeKnots - 1
  let marked := (List.finRange k).filter (fun i => p.belowList [i] g.shortLimit)
  let old := Lanes.sum ((DS5Score.groups k).map (pointTypeIEntry g D p cell))
  let full := Lanes.sum (marked.map fun i => (D.coeff (.full (cell i))).scale (armLists i).length)
  let split := Lanes.sum (marked.map fun i => Lanes.sum ((armLists i).map (pointSplitEntry g J p (cell i) i)))
  (((D.coeff .constant).add old).add full |>.scale 2).add split

def evalPoint {k : ℕ} (g : Grid) (D : NatTable) (p : Point k) : Lanes :=
  evalPointWithSplitTable g D D p

theorem evalPoint_eq {k : ℕ} (g : Grid) (D : NatTable) (p : Point k) : evalPoint g D p = eval g D p.below := by
  rw [← evalLists_eq]
  have hs (i : Fin k) : p.belowList [i] = p.below {i} := by
    simpa using p.belowList_eq (show ([i] : List (Fin k)).Nodup by simp)
  let cell := fun i => binCode (p.below {i}) g.primeKnots - 1
  have ho : (DS5Score.groups k).map (pointTypeIEntry g D p cell) =
      ((DS5Score.groups k).map List.toFinset).map (typeIEntry g D p.below cell) := by
    simp only [List.map_map, Function.comp_def]
    exact List.map_congr_left (fun s h => pointTypeIEntry_eq g D p cell (DS5Score.group_nodup h))
  have hj (i : Fin k) : (armLists i).map (pointSplitEntry g D p (cell i) i) =
      (armLists i).map (fun s => splitTerm g D p.below (cell i) i s.toFinset) := by
    exact List.map_congr_left (fun s h => pointSplitEntry_eq g D p _ i
      (DS5Score.group_nodup (List.mem_filter.mp h).1))
  dsimp only [cell] at ho hj
  simp only [evalPoint, evalPointWithSplitTable, evalLists, hs, ho, hj]

private def isSplitKey : Key → Bool
  | .split _ _ _ => true
  | _ => false

def NatTable.splitProjection (D : NatTable) : NatTable :=
  ⟨D.scale, D.entries.filter (fun pair => isSplitKey pair.1)⟩

theorem NatTable.splitProjection_coeff (D : NatTable) (a b : ℕ) (c : Option ℕ) :
    D.splitProjection.coeff (.split a b c) = D.coeff (.split a b c) := by
  cases D with
  | mk scale entries =>
    induction entries with
    | nil => rfl
    | cons x xs ih =>
      change Lanes.sum ((List.filter (fun pair : Key × Lanes => isSplitKey pair.1) (x :: xs)).map
        (fun entry => if entry.1 = .split a b c then entry.2 else ⟨0, 0⟩)) = _
      by_cases hx : isSplitKey x.1 = true
      · simp only [List.filter_cons, hx, if_true, List.map_cons, NatTable.coeff]
        exact congrArg (fun value => Lanes.add (if x.1 = .split a b c then x.2 else ⟨0, 0⟩) value) ih
      · have hne : x.1 ≠ .split a b c := fun h => hx (h ▸ rfl)
        have hf : (x :: xs).filter (fun pair => isSplitKey pair.1) = xs.filter (fun pair => isSplitKey pair.1) := by
          simp [hx]
        rw [hf]
        change _ = Lanes.add (if x.1 = .split a b c then x.2 else ⟨0, 0⟩) ((NatTable.mk scale xs).coeff (.split a b c))
        rw [if_neg hne]
        exact ih.trans (by simp [Lanes.add])

theorem evalPointWithSplitTable_eq {k : ℕ} (g : Grid) (D : NatTable) (p : Point k) :
    evalPointWithSplitTable g D D.splitProjection p = evalPoint g D p := by
  have hs (cell : ℕ) (i : Fin k) :
      pointSplitEntry g D.splitProjection p cell i = pointSplitEntry g D p cell i := by
    funext s
    simp only [pointSplitEntry, NatTable.splitProjection_coeff]
  simp only [evalPointWithSplitTable, evalPoint, hs]

end Goldbach.DS6.Finite
