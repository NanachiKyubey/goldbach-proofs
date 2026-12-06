import Goldbach.DoubleSieve7FiniteScore
import Goldbach.DoubleSieve6FiniteCharges

/-! Naturals for the five alternating table scores and the two residuals. -/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite
open DS5Score (Lanes)

inductive Column
  | first | second | third | fourth | fifth
  deriving DecidableEq

structure Five (α : Type) where
  first : α
  second : α
  third : α
  fourth : α
  fifth : α

def Five.get {α : Type} (xs : Five α) : Column → α
  | .first => xs.first
  | .second => xs.second
  | .third => xs.third
  | .fourth => xs.fourth
  | .fifth => xs.fifth

def Five.map {α β : Type} (f : α → β) (xs : Five α) : Five β :=
  ⟨f xs.first, f xs.second, f xs.third, f xs.fourth, f xs.fifth⟩

@[simp] theorem Five.get_map {α β : Type} (f : α → β) (xs : Five α) (i : Column) :
    (xs.map f).get i = f (xs.get i) := by cases i <;> rfl

inductive Component
  | score (i : Column)
  | residual (i : Column)
  | rough
  deriving DecidableEq

def Component.columns : Component → List Column
  | .score i => [i]
  | .residual .first => [.first]
  | .residual .second => [.second]
  | .residual .third => [.first, .third]
  | .residual .fourth => [.second, .fourth]
  | .residual .fifth => [.first, .third, .fifth]
  | .rough => []

inductive MeshSide
  | shared | left | right

def MeshSide.columns : MeshSide → List Column
  | .shared => [.first, .second, .third, .fourth, .fifth]
  | .left => [.first, .third, .fifth]
  | .right => [.second, .fourth]

def MeshSide.components (side : MeshSide) : List Component :=
  .rough :: side.columns.flatMap (fun i => [.score i, .residual i])

theorem MeshSide.mem_columns {side : MeshSide} {b : Component} (hb : b ∈ side.components)
    {i : Column} (hi : i ∈ b.columns) : i ∈ side.columns := by
  cases side <;> cases b with
  | rough => simp [Component.columns] at hi
  | score j => cases i <;> cases j <;> simp_all [components, columns, Component.columns]
  | residual j => cases i <;> cases j <;> simp_all [components, columns, Component.columns]

def canonicalLanes (a : Lanes) : Lanes := ⟨a.pos - a.neg, a.neg - a.pos⟩

@[simp] theorem canonicalLanes_value (a : Lanes) : (canonicalLanes a).value = a.value := by
  rcases le_total a.pos a.neg with h | h
  · simp [canonicalLanes, Lanes.value, Nat.sub_eq_zero_of_le h, Int.ofNat_sub h]
  · simp [canonicalLanes, Lanes.value, Nat.sub_eq_zero_of_le h, Int.ofNat_sub h]

def lanesEqual (a b : Lanes) : Bool := (a.pos == b.pos) && (a.neg == b.neg)

theorem lanesEqual_sound {a b : Lanes} (h : lanesEqual a b = true) : a = b := by
  cases a
  cases b
  simpa [lanesEqual] using h

def scoreAt {k : ℕ} (g : DS6.Grid) (D : NatTable) : Option (Point k) → Lanes
  | none => canonicalLanes ((D.coeff .constant).scale 2)
  | some p => canonicalLanes (evalPoint g D p)

def Five.numerator (xs : Five Lanes) (scale atom : ℕ) : Component → Lanes
  | .score i => xs.get i
  | .residual i =>
    let r1 := startNumerator xs.first atom
    let r2 := subtractNumerator atom xs.second
    let r3 := subtractNumerator r1 xs.third
    let r4 := subtractNumerator r2 xs.fourth
    let r5 := subtractNumerator r3 xs.fifth
    ⟨(⟨r1, r2, r3, r4, r5⟩ : Five ℕ).get i, 0⟩
  | .rough => ⟨scale, 0⟩

theorem Five.numerator_congr {xs ys : Five Lanes} (scale atom : ℕ) (b : Component)
    (h : ∀ i ∈ b.columns, xs.get i = ys.get i) : xs.numerator scale atom b = ys.numerator scale atom b := by
  cases b with
  | rough => rfl
  | score i => exact h i (by simp [Component.columns])
  | residual i =>
    cases i <;>
      simp_all only [Component.columns, List.mem_cons, List.not_mem_nil, or_false, Five.get, Five.numerator] <;>
      (congr 1 <;> aesop)

structure SampleRow (k : ℕ) where
  point : Point k
  scores : Five Lanes

def SampleRow.check {k : ℕ} (row : SampleRow k) (g : DS6.Grid) (tables : Five NatTable)
    (i : Column) (bins : List (List (Key × Lanes))) : Bool :=
  lanesEqual (row.scores.get i) (canonicalLanes (evalIndexedPoint g (tables.get i) bins row.point))

theorem SampleRow.check_sound {k : ℕ} {row : SampleRow k} {g : DS6.Grid} {tables : Five NatTable}
    {i : Column} {bins : List (List (Key × Lanes))} {count : ℕ}
    (hBins : bins = coefficientBins (tables.get i) count)
    (h : row.check g tables i bins = true) : row.scores.get i = scoreAt g (tables.get i) (some row.point) := by
  rw [SampleRow.check, hBins, evalIndexedPoint_eq] at h
  exact lanesEqual_sound h

end Goldbach.DS7.Finite
