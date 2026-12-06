import Goldbach.DoubleSieve6ScoreList
import Batteries.Tactic.OpenPrivate

/-! Index sparse table coefficients by their first bin for sample replay. -/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite
open DS5Score (Lanes)
open private armLists pointTypeIEntry pointSplitEntry from Goldbach.DoubleSieve6ScoreList

def coefficientBin : Key → ℕ
  | .constant => 0
  | .typeI cells _ => 3 * cells.headD 0 + 1
  | .full cell => 3 * cell + 2
  | .split cell _ _ => 3 * cell + 3

def coefficientBins (D : NatTable) (count : ℕ) : List (List (Key × Lanes)) :=
  (List.range count).map fun bin => D.entries.filter fun entry => coefficientBin entry.1 == bin

private def keyMatches : Key → Key → Bool
  | .constant, .constant => true
  | .typeI as a, .typeI bs b => (as == bs) && (a == b)
  | .full a, .full b => a == b
  | .split a b c, .split x y z => (a == x) && (b == y) && (c == z)
  | _, _ => false

private theorem keyMatches_eq {a b : Key} : keyMatches a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [keyMatches, Bool.and_eq_true, and_assoc]

private def matchingLanes (key : Key) : List (Key × Lanes) → Lanes
  | [] => ⟨0, 0⟩
  | entry :: rest =>
    if keyMatches entry.1 key then entry.2.add (matchingLanes key rest) else matchingLanes key rest

private theorem matchingLanes_eq (scale : ℕ) (key : Key) (xs : List (Key × Lanes)) :
    matchingLanes key xs = (NatTable.mk scale xs).coeff key := by
  induction xs with
  | nil => rfl
  | cons entry rest ih =>
    change (if keyMatches entry.1 key then entry.2.add (matchingLanes key rest) else matchingLanes key rest) =
      (if entry.1 = key then entry.2 else ⟨0, 0⟩).add ((NatTable.mk scale rest).coeff key)
    by_cases h : entry.1 = key <;> simp [ih, keyMatches_eq, Lanes.add, h]

def indexedCoeff (D : NatTable) (bins : List (List (Key × Lanes))) (key : Key) : Lanes :=
  match bins[coefficientBin key]? with
  | none => matchingLanes key D.entries
  | some entries => matchingLanes key entries

private theorem coeff_filter (scale : ℕ) (entries : List (Key × Lanes)) (key : Key) :
    (NatTable.mk scale (entries.filter (fun e => coefficientBin e.1 == coefficientBin key))).coeff key =
      (NatTable.mk scale entries).coeff key := by
  induction entries with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons]
    split
    · simp only [NatTable.coeff, List.map_cons, Lanes.sum, List.foldr_cons] at ih ⊢
      rw [ih]
    · rename_i h
      have hne : x.1 ≠ key := by
        intro he
        simp [he] at h
      simp only [NatTable.coeff, List.map_cons, Lanes.sum, List.foldr_cons, if_neg hne] at ih ⊢
      rw [ih]
      simp [Lanes.add]

theorem indexedCoeff_eq (D : NatTable) (count : ℕ) (key : Key) :
    indexedCoeff D (coefficientBins D count) key = D.coeff key := by
  rw [indexedCoeff, coefficientBins, List.getElem?_map]
  by_cases h : coefficientBin key < count
  · rw [List.getElem?_range h]
    exact (matchingLanes_eq D.scale key _).trans (coeff_filter _ _ _)
  · have he : (List.range count)[coefficientBin key]? = none :=
      List.getElem?_eq_none_iff.mpr (by simpa using Nat.le_of_not_gt h)
    rw [he]
    exact matchingLanes_eq D.scale key D.entries

def evalIndexedPoint {k : ℕ} (g : DS6.Grid) (D : NatTable)
    (bins : List (List (Key × Lanes))) (p : Point k) : Lanes :=
  let coeff := indexedCoeff D bins
  let cell := fun i => binCode (p.belowList [i]) g.primeKnots - 1
  let marked := (List.finRange k).filter (fun i => p.belowList [i] g.shortLimit)
  let old := Lanes.sum ((DS5Score.groups k).map fun s =>
    if p.belowList s g.typeILimit then
      let aggregate := if s.length = 1 ∨ g.aggregateKnots = [] then none
        else some (binCode (p.belowList s) g.aggregateKnots)
      coeff (.typeI ((s.map cell).insertionSort (· ≤ ·)) aggregate)
    else ⟨0, 0⟩)
  let full := Lanes.sum (marked.map fun i => (coeff (.full (cell i))).scale (armLists i).length)
  let split := Lanes.sum (marked.map fun i => Lanes.sum ((armLists i).map fun s =>
    let a := binCode (p.belowList s) g.sideKnots
    let b := binCode (p.belowList (DS5Score.rest i s)) g.sideKnots
    (coeff (.split (cell i) (min a b) none)).add
      (coeff (.split (cell i) (min a b) (some (max a b))))))
  (((coeff .constant).add old).add full |>.scale 2).add split

theorem evalIndexedPoint_eq {k : ℕ} (g : DS6.Grid) (D : NatTable) (count : ℕ) (p : Point k) :
    evalIndexedPoint g D (coefficientBins D count) p = evalPoint g D p := by
  simp only [evalIndexedPoint, evalPoint, evalPointWithSplitTable, indexedCoeff_eq]
  rfl

end Goldbach.DS7.Finite
