import Goldbach.DoubleSieve5ScoreAuxBounds
import Mathlib.Data.List.Permutation

/-! Natural-number checks of subdivisions of ordering simplices. -/

namespace Goldbach.DS5Chambers

open DS5Score

def orderRank (order : List ℕ) (j : ℕ) : ℕ :=
  if 0 < j ∧ j ≤ order.length then order.idxOf (j - 1) + 1 else 0

def orderDescent (order : List ℕ) (i : ℕ) : ℕ :=
  if orderRank order (i + 1) < orderRank order i then 1 else 0

def orderBit (order : List ℕ) (threshold j : ℕ) : ℕ :=
  if threshold ≤ orderRank order j then 1 else 0

def orderVertex (order : List ℕ) (threshold i : ℕ) : ℕ :=
  orderBit order threshold (i + 1) + orderDescent order i - orderBit order threshold i

def orderingSimplices (n r : ℕ) : List (List ℕ) :=
  (List.range n).permutations'.filter fun order =>
    ((List.ofFn fun i : Fin (n + 1) => orderDescent order i.val).sum == r)

/-- A vertex whose coordinates share a positive denominator. -/
structure Vertex (k : ℕ) where
  denominator : ℕ
  coord : Fin k → ℕ

def Vertex.edge {k : ℕ} (a b : Vertex k) (num den : ℕ) : Vertex k :=
  ⟨a.denominator * b.denominator * den, fun i =>
    (den - num) * a.coord i * b.denominator + num * b.coord i * a.denominator⟩

def orderingVertices (n : ℕ) (order : List ℕ) : Fin (n + 1) → Vertex (n + 1) :=
  fun j => ⟨1, fun i => orderVertex order (j.val + 1) i.val⟩

inductive Cuts (k : ℕ) where
  | leaf (offsets : ℕ)
  | split (i j : Fin k) (num den : ℕ) (left right : Cuts k)

def vertexBand {k : ℕ} (v : Vertex k) (s : List (Fin k)) (a : ℕ) : Bool :=
  let sum := (s.map v.coord).sum
  v.denominator * a ≤ sum && sum ≤ v.denominator * (a + 1)

def checkLeaf {k : ℕ} (allowed : List ℕ) (v : Fin k → Vertex k) (code : ℕ) : Bool :=
  allowed.contains code &&
    (groups k).all (fun s => (List.finRange k).all fun j => vertexBand (v j) s (readOffset code (mask s)))

def checkCuts {k : ℕ} (allowed : List ℕ) (v : Fin k → Vertex k) : Cuts k → Bool
  | .leaf code => checkLeaf allowed v code
  | .split i j num den left right =>
    if i ≠ j ∧ 0 < num ∧ num < den then
      let a := (v i).edge (v j) num den
      checkCuts allowed (Function.update v j a) left && checkCuts allowed (Function.update v i a) right
    else false

def checkForest (n r : ℕ) (allowed : List ℕ) (trees : List (List ℕ × Cuts (n + 1))) : Bool :=
  (orderingSimplices n r).all fun order =>
    match trees.find? (fun t => t.1 == order) with
    | none => false
    | some tree => checkCuts allowed (orderingVertices n order) tree.2

def floorFromWord {k : ℕ} (b : Fin k → ℕ) (code : ℕ) (s : List (Fin k)) : ℕ :=
  (s.map b).sum + readOffset code (mask s)

/-- Inclusive fractional floor bounds on an ordering simplex. -/
def orderBounds {n : ℕ} (order : List ℕ) (s : List (Fin (n + 1))) : ℕ × ℕ :=
  let sums := List.ofFn fun j : Fin (n + 1) =>
    (s.map fun i => orderVertex order (j.val + 1) i.val).sum
  (sums.min?.getD 0, sums.max?.getD 0 - 1)

end Goldbach.DS5Chambers
