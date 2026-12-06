import Mathlib.Data.List.Sublists
import Mathlib.Data.List.Sort

/-! Natural-number score evaluation, shared by all DS5 layouts and tables. -/

namespace Goldbach.DS5Score

/-- A signed coefficient is stored as the difference of two natural numbers. -/
structure Lanes where
  pos : ℕ
  neg : ℕ
  deriving Inhabited, BEq

namespace Lanes

def add (a b : Lanes) : Lanes := ⟨a.pos + b.pos, a.neg + b.neg⟩

def scale (n : ℕ) (a : Lanes) : Lanes := ⟨n * a.pos, n * a.neg⟩

def sum : List Lanes → Lanes := List.foldr add ⟨0, 0⟩

end Lanes

structure Grid where
  H : ℕ
  L₀ : ℕ
  primeStep : ℕ
  groupStep : ℕ
  oldStep : ℕ
  pairStep : ℕ

def Grid.primeBucket (g : Grid) (b : ℕ) : ℕ := (b - g.L₀) / g.primeStep
def Grid.groupBucket (g : Grid) (b : ℕ) : ℕ := (b - g.H / 4) / g.groupStep

structure NatTable where
  constant : Lanes
  old : List ℕ → Lanes
  direct : ℕ → Lanes
  band : ℕ → ℕ → Lanes
  joint : ℕ → ℕ → ℕ → Lanes

/-- Distinct occurrences of the same cell label remain distinct indices. -/
def groups (k : ℕ) : List (List (Fin k)) :=
  (List.finRange k).sublists.filter fun s => decide (0 < s.length ∧ s.length < k)

def marked {k : ℕ} (g : Grid) (b : Fin k → ℕ) : List (Fin k) :=
  (List.finRange k).filter fun i => decide (g.L₀ ≤ b i ∧ 8 * (b i + 1) < g.H + 2 * g.L₀)

def rest {k : ℕ} (i : Fin k) (s : List (Fin k)) : List (Fin k) :=
  (List.finRange k).filter fun j => decide (j ≠ i ∧ j ∉ s)

def oldKey {k : ℕ} (g : Grid) (b : Fin k → ℕ) (s : List (Fin k)) : List ℕ :=
  let d := if s.length = 1 then 1 else if s.length = 2 then g.pairStep else g.oldStep
  (s.map fun i => g.L₀ + (b i - g.L₀) / d * d).insertionSort (· ≤ ·)

def oldTerm {k : ℕ} (g : Grid) (τ : NatTable) (b : Fin k → ℕ)
    (f : List (Fin k) → ℕ) (s : List (Fin k)) : Lanes :=
  if 2 * f s < g.H + g.L₀ then τ.old (oldKey g b s) else ⟨0, 0⟩

def bandTerm {k : ℕ} (g : Grid) (τ : NatTable) (b : Fin k → ℕ)
    (f : List (Fin k) → ℕ) (i : Fin k) (s : List (Fin k)) : Lanes :=
  if i ∉ s ∧ g.H / 4 ≤ f s ∧ f s < g.H / 2 then
    τ.band (g.primeBucket (b i)) (g.groupBucket (f s)) else ⟨0, 0⟩

def jointTerm {k : ℕ} (g : Grid) (τ : NatTable) (b : Fin k → ℕ)
    (f : List (Fin k) → ℕ) (i : Fin k) (s : List (Fin k)) : Lanes :=
  let z := rest i s
  let u := g.groupBucket (f s)
  let v := g.groupBucket (f z)
  if i ∉ s ∧ 0 < z.length ∧ g.H / 4 ≤ min (f s) (f z) ∧ max (f s) (f z) < 3 * g.H / 5 then
    τ.joint (g.primeBucket (b i)) (min u v) (max u v) else ⟨0, 0⟩

/-- Evaluate on the individual and subset floors. D and B count ordered
choices. J uses both orientations at half the weight. -/
def eval {k : ℕ} (g : Grid) (τ : NatTable) (b : Fin k → ℕ) (f : List (Fin k) → ℕ) : Lanes :=
  let ss := groups k
  let ii := marked g b
  let old := Lanes.sum (ss.map (oldTerm g τ b f))
  let direct := Lanes.sum (ii.map fun i => (τ.direct (b i)).scale (2 ^ (k - 1)))
  let bands := Lanes.sum (ii.map fun i => Lanes.sum (ss.map (bandTerm g τ b f i)))
  let joint := Lanes.sum (ii.map fun i => Lanes.sum (ss.map (jointTerm g τ b f i)))
  ((((τ.constant.add old).add direct).add bands).scale 2).add joint

end Goldbach.DS5Score
