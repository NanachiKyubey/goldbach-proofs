import Goldbach.DoubleSieve5ScoreAuxCompute

/-! Group the floor-dependent terms before taking extrema. Complementary
groups share an offset, and the two groups of a J term omit one coordinate. -/

namespace Goldbach.DS5Score

def Lanes.le (a b : Lanes) : Bool := a.pos + b.neg ≤ b.pos + a.neg

def Lanes.positive (a : Lanes) : ℕ := a.pos - a.neg
def Lanes.negative (a : Lanes) : ℕ := a.neg - a.pos

structure Interval where
  lo : Lanes
  hi : Lanes

def Interval.ofValue (a : Lanes) : Interval := ⟨a, a⟩

def Interval.add (a b : Interval) : Interval := ⟨a.lo.add b.lo, a.hi.add b.hi⟩

def Interval.extend (a : Interval) (x : Lanes) : Interval :=
  ⟨if x.le a.lo then x else a.lo, if a.hi.le x then x else a.hi⟩

def Interval.hull : List Lanes → Interval
  | [] => ofValue ⟨0, 0⟩
  | a :: as => as.foldl extend (ofValue a)

/-- Bit `i` denotes the occurrence with index `i`, even when labels repeat. -/
def mask {k : ℕ} (s : List (Fin k)) : ℕ := (s.map fun i => 2 ^ i.val).sum

def complement {k : ℕ} (s : List (Fin k)) : List (Fin k) :=
  (List.finRange k).filter fun i => decide (i ∉ s)

def offsets (k r size : ℕ) : List ℕ :=
  let start := r - (k - size)
  List.range' start (min r size - start)

structure Slot where
  group : ℕ
  values : List (ℕ × Lanes)
  deriving BEq

structure JointSlot where
  first : ℕ
  second : ℕ
  values : List (ℕ × ℕ × Lanes)
  deriving BEq

structure Prepared where
  constant : Lanes
  slots : List Slot
  joint : List JointSlot
  deriving BEq

def Lanes.normalize (a : Lanes) : Lanes := ⟨a.positive, a.negative⟩

def Prepared.normalize (p : Prepared) : Prepared :=
  ⟨p.constant.normalize,
    p.slots.map fun s => {s with values := s.values.map fun (a, v) => (a, v.normalize)},
    p.joint.map fun s => {s with values := s.values.map fun (a, b, v) => (a, b, v.normalize)}⟩

def groupTotal {k : ℕ} (g : Grid) (τ : NatTable) (b : Fin k → ℕ)
    (ii : List (Fin k)) (s : List (Fin k)) (off : ℕ) : Lanes :=
  let f := fun _ : List (Fin k) => (s.map b).sum + off
  (oldTerm g τ b f s).add (Lanes.sum (ii.map fun i => bandTerm g τ b f i s))

def makeSlot {k : ℕ} (g : Grid) (τ : NatTable) (b : Fin k → ℕ) (r : ℕ)
    (ii : List (Fin k)) (s t : List (Fin k)) : Slot :=
  ⟨mask s, (offsets k r s.length).map fun a =>
    (a, ((groupTotal g τ b ii s a).add (groupTotal g τ b ii t (r - 1 - a))).scale 2)⟩

def makeJointSlot {k : ℕ} (g : Grid) (τ : NatTable) (b : Fin k → ℕ) (r : ℕ)
    (i : Fin k) (s z : List (Fin k)) : JointSlot :=
  let sz := (s.map b).sum
  let zz := (z.map b).sum
  let bb := g.primeBucket (b i)
  ⟨mask s, mask z, (offsets k r s.length).flatMap fun a =>
    (offsets k r z.length).filterMap fun c =>
      if r - 2 ≤ a + c ∧ a + c ≤ r - 1 then
        let u := sz + a
        let v := zz + c
        let value := if g.H / 4 ≤ min u v ∧ max u v < 3 * g.H / 5 then
          let p := g.groupBucket u
          let q := g.groupBucket v
          (τ.joint bb (min p q) (max p q)).scale 2
        else ⟨0, 0⟩
        some (a, c, value)
      else none⟩

def constantValue (xs : List Lanes) : Option Lanes :=
  match xs with
  | [] => none
  | x :: rest => if rest.all (fun y => x.le y && y.le x) then some x else none

def prepare {k : ℕ} (g : Grid) (τ : NatTable) (b : Fin k → ℕ) (r : ℕ) : Prepared :=
  let ss := groups k
  let ii := marked g b
  let direct := Lanes.sum (ii.map fun i => (τ.direct (b i)).scale (2 ^ (k - 1)))
  let start : Prepared := ⟨(τ.constant.add direct).scale 2, [], []⟩
  let singles := ss.foldl (fun acc s =>
    let t := complement s
    if mask s < mask t then
      let slot := makeSlot g τ b r ii s t
      match constantValue (slot.values.map Prod.snd) with
      | some value => { acc with constant := acc.constant.add value }
      | none => { acc with slots := slot :: acc.slots }
    else acc) start
  ii.foldl (fun acc i => ss.foldl (fun acc s =>
    let z := rest i s
    if i ∉ s ∧ 0 < z.length ∧ mask s < mask z then
      let slot := makeJointSlot g τ b r i s z
      match constantValue (slot.values.map fun x => x.2.2) with
      | some value => { acc with constant := acc.constant.add value }
      | none => { acc with joint := slot :: acc.joint }
    else acc) acc) singles

/-- Three bits per subset floor offset suffice through degree seven. -/
def readOffset (code m : ℕ) : ℕ := (code >>> (3 * m)) % 8

def within (lo hi m a : ℕ) : Bool := readOffset lo m ≤ a && a ≤ readOffset hi m

def bounds (p : Prepared) (lo hi : ℕ) : Interval :=
  let base := Interval.ofValue p.constant
  let singles := p.slots.foldl (fun acc slot =>
    let values := slot.values.filterMap fun (a, v) =>
      if within lo hi slot.group a then some v else none
    acc.add (Interval.hull values)) base
  p.joint.foldl (fun acc slot =>
    let values := slot.values.filterMap fun (a, c, v) =>
      if within lo hi slot.first a && within lo hi slot.second c then some v else none
    acc.add (Interval.hull values)) singles

/-- Coefficients are packed into 31-bit lanes. An odd lane encodes a
negative coefficient, while an even lane encodes a nonnegative one. -/
def decode (lane : ℕ) : Lanes :=
  if lane % 2 = 0 then ⟨lane / 2, 0⟩ else ⟨0, lane / 2⟩

/-- Sparse balanced search over words of 16 adjacent lanes. -/
inductive Words where
  | empty
  | node (address word : ℕ) (left right : Words)

def Words.get (tree : Words) (key : ℕ) : ℕ :=
  match tree with
  | .empty => 0
  | .node address word left right =>
    if key == address then word else
      if key < address then left.get key else right.get key

def Words.coeff (tree : Words) (key : ℕ) : Lanes :=
  decode ((tree.get (key / 16) >>> (31 * (key % 16))) % (2 ^ 31))

def oldAddress (radix : ℕ) (cells : List ℕ) : ℕ :=
  cells.foldl (fun a b => radix * a + b + 1) 0

def packedTable (radix constant : ℕ) (old direct band joint : Words) : NatTable :=
  ⟨decode constant,
    fun cells => if cells.all (fun b => b + 1 < radix) then old.coeff (oldAddress radix cells)
      else ⟨0, 0⟩,
    direct.coeff,
    fun a b => if b < radix then band.coeff (radix * a + b) else ⟨0, 0⟩,
    fun a b c => if b < radix ∧ c < radix then joint.coeff (radix * (radix * a + b) + c)
      else ⟨0, 0⟩⟩

end Goldbach.DS5Score
