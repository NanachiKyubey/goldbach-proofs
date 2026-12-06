import Goldbach.DoubleSieveSignAuxCompute

/-!
# Double sieve mean certificate: the kernel-facing computations (module D-data)

Natural numbers only, no Mathlib import: the data shards `Goldbach/DoubleSieveMeanDataShard*.lean`
evaluate these functions with `decide +kernel`. Soundness against the frozen `dsMidTerm`,
`dsErrorTerm`, `dsSimplexTerm`, `dsGridOK` of `Goldbach/DoubleSieveDefs.lean` is proved in
`Goldbach/DoubleSieveMeanDataSound.lean`.

* The density grid is a list `G` of words of 256 lanes of 48 bits: `dsGV G i` is lane `i % 256` of
  word `i / 256`.
* A table is the storage words `T1 T2 T3` of S-core (`DSSign.dsF1/2/3`); `neg = true` stands for
  the negated table `dsNeg`. A signed integer is carried as a pair of naturals (positive part,
  negative part), one of them zero.
* `dsQ q …` is quantity `q` of one mark box (`0`, `1`: positive and negative part of the midpoint
  term of a cube box; `2`: error term of a cube box; `3`, `4`: positive and negative part of the
  simplex term of a simplex box), from the data of the box: length `k`, cell sum `s`, symmetry
  factor `sym`, products `p = ∏ b`, `p1 = ∏ (b+1)`, `p2 = ∏ (2b+1)`, least cell `m`, `kf = k!`.
* `dsS1`, `dsS2`, `dsS3`, `dsS3F`: sums of `dsQ` over the singles, pairs, triples in the order and
  with the bounds of the frozen `dsBoxesBetween k 40 0 169`.
-/

namespace Goldbach.DSMean

open Goldbach.DSSign

noncomputable section

/-- Lane `i % 256` (48 bits) of word `i / 256` of the grid data. -/
def dsGV (G : List Nat) (i : Nat) : Nat :=
  Nat.mod (Nat.shiftRight (dsNth G (Nat.div i 256)) (Nat.mul 48 (Nat.mod i 256))) 281474976710656

/-- Positive part of the numerator of a field (`neg`: of the negated table). -/
def dsNP (neg : Bool) (fd : Nat) : Nat :=
  if neg then 40000 - min (fd - 16777216) 80000 else min (fd - 16777216) 80000 - 40000

/-- Negative part of the numerator of a field. -/
def dsNN (neg : Bool) (fd : Nat) : Nat :=
  if neg then min (fd - 16777216) 80000 - 40000 else 40000 - min (fd - 16777216) 80000

/-- Midpoint node of a cube box. -/
def dsNode (s k : Nat) : Nat := (600 - 2 * s - k) * 32

/-- Simplex node. -/
def dsNodeS (s : Nat) : Nat := if s = 169 then (600 - 2 * s - 1) * 32 else (600 - 2 * s - 5) * 32

/-- Positive part of the simplex term: `c ≥ 0` (`cN = 0`) and `dev ≤ base`. -/
def dsSimpP (G : List Nat) (cP cN k s sym p p1 m kf : Nat) : Nat :=
  if cN = 0 then
    if 30020000000 * dsNodeS s ≤ 19200 * dsGV G (dsNodeS s) then
      cP * (19200 * dsGV G (dsNodeS s) - 30020000000 * dsNodeS s) *
          (if s = 169 then (k * m) ^ k else 1) /
        (10000 * sym * kf * dsNodeS s * (if s = 169 then p * (k * m + 1) ^ k else p1))
    else 0
  else 0

/-- Negative part of the simplex term (a ceiling). -/
def dsSimpN (G : List Nat) (cP cN k s sym p p1 m kf : Nat) : Nat :=
  if cN = 0 then
    if 30020000000 * dsNodeS s ≤ 19200 * dsGV G (dsNodeS s) then 0
    else
      (cP * (30020000000 * dsNodeS s - 19200 * dsGV G (dsNodeS s)) *
          (if s = 169 then (k * m) ^ k else 1) +
        10000 * sym * kf * dsNodeS s * (if s = 169 then p * (k * m + 1) ^ k else p1) - 1) /
        (10000 * sym * kf * dsNodeS s * (if s = 169 then p * (k * m + 1) ^ k else p1))
  else
    (cN * (19200 * dsGV G (dsNodeS s) + 30020000000 * dsNodeS s) * (if s = 169 then 1 else m + 1) +
        10000 * sym * kf * dsNodeS s * (if s = 169 then p else p1 * m) - 1) /
      (10000 * sym * kf * dsNodeS s * (if s = 169 then p else p1 * m))

/-- Quantity `q` of one box with numerator `nP - nN`. -/
def dsQ (q : Nat) (G : List Nat) (nP nN k s sym p p1 p2 m kf : Nat) : Nat :=
  if q = 0 then
    (if s + k ≤ 170 ∨ (k = 3 ∧ s = 168) then
      nP * 2 ^ k * 19200 * dsGV G (dsNode s k) / (10000 * dsNode s k * sym * p2) else 0)
  else if q = 1 then
    (if s + k ≤ 170 ∨ (k = 3 ∧ s = 168) then
      (nN * 2 ^ k * 19200 * dsGV G (dsNode s k) + 10000 * dsNode s k * sym * p2 - 1) /
        (10000 * dsNode s k * sym * p2) else 0)
  else if q = 2 then
    (if s + k ≤ 170 ∨ (k = 3 ∧ s = 168) then
      (10 ^ 8 * k * (nP + nN) + 10000 * sym * p - 1) / (10000 * sym * p) else 0)
  else if q = 3 then
    (if 170 < s + k then
      (if s = 169 then dsSimpP G nP nN k s sym p p1 m kf else dsSimpP G nN nP k s sym p p1 m kf)
      else 0)
  else
    (if 170 < s + k then
      (if s = 169 then dsSimpN G nP nN k s sym p p1 m kf else dsSimpN G nN nP k s sym p p1 m kf)
      else 0)

/-- A single `[a]`. -/
def dsQ1 (q : Nat) (neg : Bool) (G : List Nat) (T1 a : Nat) : Nat :=
  dsQ q G (dsNP neg (dsF1 T1 a)) (dsNN neg (dsF1 T1 a)) 1 a 1 a (a + 1) (2 * a + 1) a 1

/-- A pair `[a, b]`, `a ≤ b`. -/
def dsQ2 (q : Nat) (neg : Bool) (G : List Nat) (T2 a b : Nat) : Nat :=
  dsQ q G (dsNP neg (dsF2 T2 a b)) (dsNN neg (dsF2 T2 a b)) 2 (a + b) (if a = b then 2 else 1)
    (a * b) ((a + 1) * (b + 1)) ((2 * a + 1) * (2 * b + 1)) a 2

/-- The field of a triple `[a, b, c]`. -/
def dsFd3 (T3 : List Nat) (a b c : Nat) : Nat := dsF3 (dsNth T3 (a - 40)) (50 * (b - 40)) c

/-- A triple `[a, b, c]`, `a ≤ b ≤ c`. -/
def dsQ3 (q : Nat) (neg : Bool) (G : List Nat) (T3 : List Nat) (a b c : Nat) : Nat :=
  dsQ q G (dsNP neg (dsFd3 T3 a b c)) (dsNN neg (dsFd3 T3 a b c)) 3 (a + b + c)
    (if a = c then 6 else if a = b ∨ b = c then 2 else 1)
    (a * b * c) ((a + 1) * (b + 1) * (c + 1)) ((2 * a + 1) * (2 * b + 1) * (2 * c + 1)) a 6

/-- Singles with cell in `[lo, hi)`. -/
def dsS1 (q : Nat) (neg : Bool) (G : List Nat) (T1 lo hi : Nat) : Nat :=
  dsLoopSum (fun a => dsQ1 q neg G T1 a) lo hi

/-- Pairs with first cell in `[lo, hi)`. -/
def dsS2 (q : Nat) (neg : Bool) (G : List Nat) (T2 lo hi : Nat) : Nat :=
  dsLoopSum (fun a => dsLoopSum (fun b => dsQ2 q neg G T2 a b) a (170 - a)) lo hi

/-- Triples with first cell `a` and second cell in `[lo, hi)`. -/
def dsS3 (q : Nat) (neg : Bool) (G : List Nat) (T3 : List Nat) (a lo hi : Nat) : Nat :=
  dsLoopSum (fun b => dsLoopSum (fun c => dsQ3 q neg G T3 a b c) b (170 - a - b)) lo hi

/-- Triples with first cell in `[lo, hi)`. -/
def dsS3F (q : Nat) (neg : Bool) (G : List Nat) (T3 : List Nat) (lo hi : Nat) : Nat :=
  dsLoopSum (fun a => dsS3 q neg G T3 a a ((169 - a) / 2 + 1)) lo hi

/-- Quantity `q` summed over all mark boxes. -/
def dsTot (q : Nat) (neg : Bool) (G : List Nat) (T1 T2 : Nat) (T3 : List Nat) : Nat :=
  dsS1 q neg G T1 40 170 + dsS2 q neg G T2 40 85 + dsS3F q neg G T3 40 57

/-! ## The grid -/

/-- Initial rows: `f i = 10^12`. -/
def dsGridInit (G : List Nat) (i : Nat) : Bool := Nat.beq (dsGV G i) 1000000000000

/-- One step of the recurrence of `dsGridOK`. -/
def dsGridStep (G : List Nat) (i : Nat) : Bool :=
  Nat.beq (dsGV G i)
    (dsGV G (i - 1) + ((i - 2560) * dsGV G (i - 2560 - 1) + (i - 2560 - 1) * dsGV G (i - 2560)) /
      (2 * (i - 2560) * (i - 2560 - 1)))

end

end Goldbach.DSMean
