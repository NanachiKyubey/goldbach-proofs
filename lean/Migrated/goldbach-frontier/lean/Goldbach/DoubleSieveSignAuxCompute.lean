/-!
# Double sieve sign certificate: the kernel-facing computations (no imports)

Everything the data shards evaluate with `decide +kernel` lives here, on natural numbers only and
without any import, so a shard needs only this file and the table data. The soundness against the
frozen definitions of `Goldbach/DoubleSieveDefs.lean` is proved in `DoubleSieveSignAuxEval.lean`
(evaluator = `dsPoly`), `DoubleSieveSignAuxEnum.lean` (the chunk checks cover every `dsValid`
list), `DoubleSieveSignAuxMass.lean` (overshoot terms of `dsRMass`) and `DoubleSieveSign.lean`.

The functions are written with the recursors `Nat.rec`, `List.rec`, `Bool.rec` and the primitive
operations `Nat.add`, `Nat.mul`, `Nat.sub`, `Nat.div`, `Nat.mod`, `Nat.shiftRight`, `Nat.ble`,
`Nat.blt`, `Nat.beq` (all GMP-accelerated in the kernel) on raw literals: no instance unfolding,
no `match` compilation, no `brecOn` (about 4× fewer kernel reductions than ordinary definitions).

## Storage format of a table (`T1 T2 : ℕ`, `T3 : List ℕ`)

Words of 25-bit fields, `dsDig T i = ⌊T / 2^(25 i)⌋ mod 2^25`. The field of an eligible sorted
cell list `b` (cells `≥ 40`, length 1–3, sum `≤ 169`) is `2^24 + 40000 + τ b`, with `x = c - 40`:

* singles `[a]`: field `x_a` of `T1` (130 fields);
* pairs `[a, b]`, `a ≤ b`: field `90 x_a + x_b` of `T2` (4050 fields);
* triples `[a, b, c]`, `a ≤ b ≤ c`: field `50 x_b + x_c` of the row `x_a` of `T3`
  (`T3` = 17 rows of 1250 fields).

The neutral field (entry `0`) is `2^24 + 40000 = 16817216`. `dsTabWF` checks all fields
(`2^24 ≤ field ≤ 2^24 + 80000`); the table is `dsTableOf T1 T2 T3` (clamped, see the Eval file).

## The evaluator

For a sorted cell list `cells` (all `≥ 40`) of a label list with weighted sum `s` and `nf` prime
factors, `dsAccN T1 T2 T3 plus s nf cells = 10000 + Σ (2^24 + 40000 + value)` over the marks of one
to three positions with cell sum `< 170` (sure marks: `value = τ`; absent: `0`; straddle:
`max τ 0` / `min τ 0`). So `dsPoly = acc mod 2^24 - 40000 ⌊acc / 2^24⌋`.
A mark with `bs + j ≤ 170` is sure for every `s, nf`; only pairs with `bs = 169` and triples with
`bs ∈ {168, 169}` need the status test (`dsBnd`).
-/

namespace Goldbach.DSSign

/- Kernel-only definitions (recursors): no compiled code is needed. -/
noncomputable section

local macro "nl(" n:num ")" : term => `(nat_lit $n)

/-- Field `i` of `T` (25 bits). -/
def dsDig (T i : Nat) : Nat := Nat.mod (Nat.shiftRight T (Nat.mul nl(25) i)) nl(33554432)

/-- Entry `i` of a list (`0` past the end). -/
def dsNth (l : List Nat) : Nat → Nat :=
  @List.rec Nat (fun _ => Nat → Nat) (fun _ => nl(0))
    (fun x _ ih i => @Nat.rec (fun _ => Nat) x (fun j _ => ih j) i) l

/-- Field of a single, a pair, a triple. -/
def dsF1 (T1 a : Nat) : Nat := dsDig T1 (Nat.sub a nl(40))
def dsF2 (T2 a b : Nat) : Nat := dsDig T2 (Nat.sub (Nat.add (Nat.mul nl(90) (Nat.sub a nl(40))) b) nl(40))
def dsF3 (R k3 c : Nat) : Nat := dsDig R (Nat.sub (Nat.add k3 c) nl(40))

/-- A mark with `bs + j ≥ 171` (and `bs ≤ 169`), field `dd`.
Sure iff `300 + bs ≤ 170 + s`; absent iff `170 + nf + s ≤ 300 + bs + j`; else straddle. -/
def dsBnd (plus : Bool) (s nf bs j dd acc : Nat) : Nat :=
  @Bool.rec (fun _ => Nat)
    (@Bool.rec (fun _ => Nat)
      (Nat.add acc (@Bool.rec (fun _ => Nat)
          (@Bool.rec (fun _ => Nat) dd nl(16817216) (Nat.ble dd nl(16817216)))
          (@Bool.rec (fun _ => Nat) nl(16817216) dd (Nat.ble dd nl(16817216)))
          plus))
      (Nat.add acc nl(16817216))
      (Nat.ble (Nat.add (Nat.add nl(170) nf) s) (Nat.add (Nat.add nl(300) bs) j)))
    (Nat.add acc dd)
    (Nat.ble (Nat.add nl(300) bs) (Nat.add nl(170) s))

/-- Triples `(a, b, c)`, `c` over `l`; `R` is the row of `a`, `k3 = 50 (b - 40)`, `bs = a + b`. -/
def dsGo3 (R : Nat) (plus : Bool) (s nf k3 bs : Nat) (l : List Nat) : Nat → Nat :=
  @List.rec Nat (fun _ => Nat → Nat) (fun acc => acc)
    (fun c _ ih acc =>
      @Bool.rec (fun _ => Nat)
        (@Bool.rec (fun _ => Nat) acc
          (ih (dsBnd plus s nf (Nat.add bs c) nl(3) (dsF3 R k3 c) acc))
          (Nat.blt (Nat.add bs c) nl(170)))
        (ih (Nat.add acc (dsF3 R k3 c)))
        (Nat.ble (Nat.add bs c) nl(167))) l

/-- Pairs `(a, b)`, `b` over `l`, each followed by its triples. -/
def dsGo2 (T2 : Nat) (T3 : List Nat) (plus : Bool) (s nf a : Nat) (l : List Nat) : Nat → Nat :=
  @List.rec Nat (fun _ => Nat → Nat) (fun acc => acc)
    (fun b l' ih acc =>
      @Bool.rec (fun _ => Nat)
        (@Bool.rec (fun _ => Nat) acc
          (ih (dsBnd plus s nf (Nat.add a b) nl(2) (dsF2 T2 a b) acc))
          (Nat.blt (Nat.add a b) nl(170)))
        (ih (dsGo3 (dsNth T3 (Nat.sub a nl(40))) plus s nf (Nat.mul nl(50) (Nat.sub b nl(40)))
          (Nat.add a b) l' (Nat.add acc (dsF2 T2 a b))))
        (Nat.ble (Nat.add a b) nl(168))) l

/-- Singles `a` over `l`, each followed by its pairs. -/
def dsGo1 (T1 T2 : Nat) (T3 : List Nat) (plus : Bool) (s nf : Nat) (l : List Nat) : Nat → Nat :=
  @List.rec Nat (fun _ => Nat → Nat) (fun acc => acc)
    (fun a l' ih acc =>
      @Bool.rec (fun _ => Nat) acc
        (ih (dsGo2 T2 T3 plus s nf a l' (Nat.add acc (dsF1 T1 a))))
        (Nat.blt a nl(170))) l

/-- The accumulator of a list: `10000 + Σ` fields of the marks. -/
def dsAccN (T1 T2 : Nat) (T3 : List Nat) (plus : Bool) (s nf : Nat) (cells : List Nat) : Nat :=
  dsGo1 T1 T2 T3 plus s nf cells nl(10000)

/-- The test of one list with weighted sum `s`, `nf` prime factors and `len` entries:
majorant `40000 K ≤ P`, minorant `P ≤ 40000 K` unless `len = nf = 5` (squarefree, five primes),
where `acc = P + 2^24 K`. -/
def dsTestN (T1 T2 : Nat) (T3 : List Nat) (plus : Bool) (s nf len : Nat) (cells : List Nat) : Bool :=
  @Bool.rec (fun _ => Bool)
    (@Bool.rec (fun _ => Bool)
      (Nat.ble (Nat.mod (dsAccN T1 T2 T3 false s nf cells) nl(16777216))
        (Nat.mul nl(40000) (Nat.shiftRight (dsAccN T1 T2 T3 false s nf cells) nl(24))))
      true
      (@Bool.rec (fun _ => Bool) false (Nat.beq nf nl(5)) (Nat.beq len nl(5))))
    (Nat.ble (Nat.mul nl(40000) (Nat.shiftRight (dsAccN T1 T2 T3 true s nf cells) nl(24)))
      (Nat.mod (dsAccN T1 T2 T3 true s nf cells) nl(16777216)))
    plus

/-! ## Loops and the enumerator -/

/-- `f k` for all `lo ≤ k < hi` (descending from `hi - 1`; the loop variable is a literal). -/
def dsLoop (f : Nat → Bool) (lo hi : Nat) : Bool :=
  @Nat.rec (fun _ => Bool) true
    (fun k ih => @Bool.rec (fun _ => Bool) (@Bool.rec (fun _ => Bool) false ih (f k)) true (Nat.blt k lo)) hi

/-- `Σ f k` over `lo ≤ k < hi`. -/
def dsLoopSum (f : Nat → Nat) (lo hi : Nat) : Nat :=
  @Nat.rec (fun _ => Nat) nl(0)
    (fun k ih => @Bool.rec (fun _ => Nat) (Nat.add (f k) ih) nl(0) (Nat.blt k lo)) hi

/-- Append one cell. -/
def dsSnoc (l : List Nat) (c : Nat) : List Nat :=
  @List.rec Nat (fun _ => List Nat) [c] (fun x _ ih => x :: ih) l

def dsMinN (a b : Nat) : Nat := @Bool.rec (fun _ => Nat) b a (Nat.ble a b)
def dsMaxN (a b : Nat) : Nat := @Bool.rec (fun _ => Nat) a b (Nat.ble a b)

/-- The prefix is a valid list (`2 ≤ len`, `300 < s + nf`) and passes the test. -/
def dsLeaf (T1 T2 : Nat) (T3 : List Nat) (plus : Bool) (s nf len : Nat) (cells : List Nat) : Bool :=
  @Bool.rec (fun _ => Bool) true (dsTestN T1 T2 T3 plus s nf len cells)
    (@Bool.rec (fun _ => Bool) false (Nat.blt nl(300) (Nat.add s nf)) (Nat.ble nl(2) len))

/-- Lowest cell of a next label with multiplicity `m` (`m ≥ 2` needs `c ≥ 85`). -/
def dsLoM (lo m : Nat) : Nat := @Bool.rec (fun _ => Nat) (dsMaxN lo nl(85)) lo (Nat.beq m nl(1))

/-- End of the cells after which another label fits: `c (m + 1) ≤ 299 - s`, `nf + m < 7`. -/
def dsExtHi (s nf m : Nat) : Nat :=
  @Bool.rec (fun _ => Nat) nl(0) (Nat.add (Nat.div (Nat.sub nl(299) s) (Nat.add m nl(1))) nl(1))
    (Nat.blt (Nat.add nf m) nl(7))

/-- Start of the cells that close a valid list: `c m ≥ 301 - nf - m - s` (and not below the
extendable range). -/
def dsFinLo (lo s nf m : Nat) : Nat :=
  dsMaxN (dsMaxN (dsLoM lo m) (dsExtHi s nf m))
    (Nat.div (Nat.sub (Nat.add (Nat.sub (Nat.sub (Nat.sub nl(301) nf) m) s) m) nl(1)) m)

/-- Children with multiplicity `m` and cell in `[clo, chi)`: cells in `[dsLoM, dsExtHi)` and in
`[dsFinLo, (299 - s)/m + 1)`. -/
def dsKids (ih : Nat → Nat → Nat → Nat → List Nat → Bool) (lo s nf len : Nat) (cells : List Nat)
    (clo chi m : Nat) : Bool :=
  @Bool.rec (fun _ => Bool) false
    (dsLoop (fun c => ih c (Nat.add s (Nat.mul c m)) (Nat.add nf m) (Nat.add len nl(1)) (dsSnoc cells c))
      (dsMaxN (dsFinLo lo s nf m) clo) (dsMinN (Nat.add (Nat.div (Nat.sub nl(299) s) m) nl(1)) chi))
    (dsLoop (fun c => ih c (Nat.add s (Nat.mul c m)) (Nat.add nf m) (Nat.add len nl(1)) (dsSnoc cells c))
      (dsMaxN (dsLoM lo m) clo) (dsMinN (dsExtHi s nf m) chi))

/-- Multiplicities `1 ≤ m < min (8 - nf) ((299 - s)/lo + 1)`. -/
def dsMHi (lo s nf : Nat) : Nat := dsMinN (Nat.sub nl(8) nf) (Nat.add (Nat.div (Nat.sub nl(299) s) lo) nl(1))

/-- All valid lists extending a prefix (cells `cells`, last cell `lo`, weighted sum `s`, `nf` prime
factors, `len` entries) by at most `fuel` labels pass the test. -/
def dsNode (T1 T2 : Nat) (T3 : List Nat) (plus : Bool) (fuel : Nat) :
    Nat → Nat → Nat → Nat → List Nat → Bool :=
  @Nat.rec (fun _ => Nat → Nat → Nat → Nat → List Nat → Bool)
    (fun _ s nf len cells => dsLeaf T1 T2 T3 plus s nf len cells)
    (fun _ ih lo s nf len cells =>
      @Bool.rec (fun _ => Bool) false
        (dsLoop (dsKids ih lo s nf len cells nl(0) nl(300)) nl(1) (dsMHi lo s nf))
        (dsLeaf T1 T2 T3 plus s nf len cells)) fuel

/-- Multiplicities `m < dsMTop c` are allowed for the cell `c` (`m ≥ 2` needs `c ≥ 85`). -/
def dsMTop (c : Nat) : Nat := @Bool.rec (fun _ => Nat) nl(2) nl(8) (Nat.blt nl(84) c)

/-! ## Chunk checks (the statements of the data shards)

`dsChunk T1 T2 T3 plus c1 c2 lo hi`: every valid list whose first two cells are `c1 ≤ c2` and whose
third cell lies in `[lo, hi)` passes; if `lo ≤ c2`, so do the lists of length two with cells
`c1, c2`. `dsChunk1 … c1 lo hi`: every valid list with first cell `c1` and second cell in `[lo, hi)`.
`dsChunk0 … lo hi`: every valid list with first cell in `[lo, hi)`. Join lemmas in
`DoubleSieveSign.lean`; `dsChunk0 T1 T2 T3 plus 40 300 = true` gives the sign certificate. -/

/-- The prefix `[(c1, m1), (c2, m2)]`: its own test if `lo ≤ c2`, and its children with third cell
in `[lo, hi)`. -/
def dsPre2 (T1 T2 : Nat) (T3 : List Nat) (plus : Bool) (c1 c2 lo hi s nf : Nat) : Bool :=
  @Bool.rec (fun _ => Bool) false
    (dsLoop (dsKids (dsNode T1 T2 T3 plus nl(4)) c2 s nf nl(2) [c1, c2] lo hi) nl(1) (dsMHi c2 s nf))
    (@Bool.rec (fun _ => Bool) true (dsLeaf T1 T2 T3 plus s nf nl(2) [c1, c2]) (Nat.ble lo c2))

def dsChunk (T1 T2 : Nat) (T3 : List Nat) (plus : Bool) (c1 c2 lo hi : Nat) : Bool :=
  dsLoop (fun m1 =>
    dsLoop (fun m2 =>
      @Bool.rec (fun _ => Bool) true
        (dsPre2 T1 T2 T3 plus c1 c2 lo hi (Nat.add (Nat.mul c1 m1) (Nat.mul c2 m2)) (Nat.add m1 m2))
        (Nat.blt (Nat.add (Nat.mul c1 m1) (Nat.mul c2 m2)) nl(300)))
      nl(1) (dsMinN (Nat.sub nl(8) m1) (dsMTop c2)))
    nl(1) (dsMTop c1)

def dsChunk1 (T1 T2 : Nat) (T3 : List Nat) (plus : Bool) (c1 lo hi : Nat) : Bool :=
  dsLoop (fun c2 => dsChunk T1 T2 T3 plus c1 c2 c2 nl(300)) lo (dsMinN hi (Nat.sub nl(300) c1))

def dsChunk0 (T1 T2 : Nat) (T3 : List Nat) (plus : Bool) (lo hi : Nat) : Bool :=
  dsLoop (fun c1 => dsChunk1 T1 T2 T3 plus c1 c1 nl(300)) lo (dsMinN hi nl(150))

/-! ## Well-formed tables -/

/-- `2^24 ≤ field ≤ 2^24 + 80000` for the fields `0, …, n - 1` of `T`. -/
def dsWordWF (T n : Nat) : Bool :=
  dsLoop (fun i => @Bool.rec (fun _ => Bool) false (Nat.ble (dsDig T i) nl(16857216))
    (Nat.ble nl(16777216) (dsDig T i))) nl(0) n

/-- All fields read by the evaluator are well formed (17 rows of triples). -/
def dsTabWF (T1 T2 : Nat) (T3 : List Nat) : Bool :=
  @Bool.rec (fun _ => Bool) false
    (@Bool.rec (fun _ => Bool) false
      (dsLoop (fun r => dsWordWF (dsNth T3 r) nl(1250)) nl(0) nl(17))
      (dsWordWF T2 nl(4050)))
    (dsWordWF T1 nl(130))

/-! ## Overshoot terms of `dsRMass` (per-list ceilings at scale `10^30`) -/

/-- `count x l`. -/
def dsCnt (x : Nat) (l : List Nat) : Nat :=
  @List.rec Nat (fun _ => Nat) nl(0)
    (fun y _ ih => @Bool.rec (fun _ => Nat) ih (Nat.add ih nl(1)) (Nat.beq y x)) l

/-- `dsSym` (product of the factorials of the multiplicities), via `dsSym (x :: l) = (count x l + 1) dsSym l`. -/
def dsSymN (l : List Nat) : Nat :=
  @List.rec Nat (fun _ => Nat) nl(1) (fun x l' ih => Nat.mul (Nat.add (dsCnt x l') nl(1)) ih) l

def dsProdN (l : List Nat) : Nat :=
  @List.rec Nat (fun _ => Nat) nl(1) (fun x _ ih => Nat.mul x ih) l

def dsSumN (l : List Nat) : Nat :=
  @List.rec Nat (fun _ => Nat) nl(0) (fun x _ ih => Nat.add x ih) l

/-- `24 · dsIH5 σ`. -/
def dsIHN (σ : Nat) : Nat :=
  @Bool.rec (fun _ => Nat)
    (@Bool.rec (fun _ => Nat) nl(0) nl(11) (@Bool.rec (fun _ => Bool) (Nat.beq σ nl(3)) true (Nat.beq σ nl(2))))
    nl(1) (@Bool.rec (fun _ => Bool) (Nat.beq σ nl(4)) true (Nat.beq σ nl(1)))

/-- `⌈10^30 · r w / (800 · sym · prod)⌉` for the five cells `b` (sorted, sum in `[296, 299]`),
`r = max (dsPoly τ false) 0`, `w = 24 · dsIH5 (300 - Σ b)`. -/
def dsRTerm (T1 T2 : Nat) (T3 : List Nat) (b : List Nat) : Nat :=
  Nat.div
    (Nat.sub
      (Nat.add
        (Nat.mul nl(1000000000000000000000000000000)
          (Nat.mul
            (Nat.sub (Nat.mod (dsAccN T1 T2 T3 false (dsSumN b) nl(5) b) nl(16777216))
              (Nat.mul nl(40000) (Nat.shiftRight (dsAccN T1 T2 T3 false (dsSumN b) nl(5) b) nl(24))))
            (dsIHN (Nat.sub nl(300) (dsSumN b)))))
        (Nat.mul nl(800) (Nat.mul (dsSymN b) (dsProdN b))))
      nl(1))
    (Nat.mul nl(800) (Nat.mul (dsSymN b) (dsProdN b)))

/-- Mirror of `dsBoxesBetween k lo smin smax`, summing `g (pre ++ box)`. -/
def dsBoxSum (g : List Nat → Nat) (k : Nat) : Nat → Nat → Nat → List Nat → Nat :=
  @Nat.rec (fun _ => Nat → Nat → Nat → List Nat → Nat)
    (fun _ smin _ pre => @Bool.rec (fun _ => Nat) nl(0) (g pre) (Nat.beq smin nl(0)))
    (fun k ih lo smin smax pre =>
      dsLoopSum (fun b => ih b (Nat.sub smin b) (Nat.sub smax b) (dsSnoc pre b))
        lo (Nat.add (Nat.div smax (Nat.add k nl(1))) nl(1))) k

/-- Overshoot chunk: `Σ dsRTerm` over the five-prime boxes `[b1, b2, …]` with `b2 ∈ [lo, hi)`. -/
def dsRChunk (T1 T2 : Nat) (T3 : List Nat) (b1 lo hi : Nat) : Nat :=
  dsLoopSum (fun b2 => dsBoxSum (dsRTerm T1 T2 T3) nl(3) b2 (Nat.sub (Nat.sub nl(296) b1) b2)
      (Nat.sub (Nat.sub nl(299) b1) b2) [b1, b2])
    lo (dsMinN hi (Nat.add (Nat.div (Nat.sub nl(299) b1) nl(4)) nl(1)))

/-- Overshoot sum over the boxes with first cell in `[lo, hi)`. -/
def dsRChunk0 (T1 T2 : Nat) (T3 : List Nat) (lo hi : Nat) : Nat :=
  dsLoopSum (fun b1 => dsRChunk T1 T2 T3 b1 b1 nl(300)) lo (dsMinN hi nl(60))

end

end Goldbach.DSSign
