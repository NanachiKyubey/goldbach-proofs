/-!
# Double sieve 4 sign certificate: the kernel-facing computations (no imports)

Everything the data shards evaluate with `decide +kernel` lives here, on natural numbers only and
without any import, so a shard needs only this file and the table data. The soundness against the
frozen definitions of `Goldbach/DoubleSieve4Defs.lean` is proved in `DoubleSieve4SignAuxEval.lean`
(evaluator = `ds4Poly`), `DoubleSieve4SignAuxEnum.lean` (the chunk checks cover every `ds4Valid`
list), `DoubleSieve4SignAuxMass.lean`, `DoubleSieve4SignAuxMassTerm.lean` (overshoot terms of `ds4RMassK`) and
`DoubleSieve4Sign.lean` (interfaces and full specification of the certificate shards).

The functions are written with the recursors `Nat.rec`, `List.rec`, `Bool.rec` and the primitive
operations `Nat.add`, `Nat.mul`, `Nat.sub`, `Nat.div`, `Nat.mod`, `Nat.shiftRight`, `Nat.ble`,
`Nat.blt`, `Nat.beq` (all GMP-accelerated in the kernel) on raw literals: no instance unfolding,
no `match` compilation, no `brecOn`.

## Storage format of a table (`T1 : ℕ`, `T2 T3 T4 : List ℕ`)

Words of 39-bit fields, `ds4Dig T i = ⌊T / 2^(39 i)⌋ mod 2^39`. The field of an eligible sorted cell
list `b` (length 1 to 4, cells `≥ 83`, sum `≤ 361`) is `2^38 + 5·10^8 + τ b`, with `x = c - 83`:

* singles `[a]`: field `x_a` of `T1` (279 fields);
* pairs `[a, b]`, `a ≤ b`: field `x_b` of the row `x_a` of `T2` (98 rows of 196 fields);
* triples `[a, b, c]`: field `113 x_b + x_c` of the row `x_a` of `T3` (38 rows of 6441 fields);
* quadruples `[a, b, c, d]`: field `450 x_b + 30 x_c + x_d` of the row `x_a` of `T4` (8 rows of 4500 fields).

The neutral field (entry `0`, and every slot that is not eligible) is `2^38 + 5·10^8 = 275377906944`.
`ds4TabWF` checks `2^38 ≤ field ≤ 2^38 + 10^9` on all slots; the table is `ds4TableOf T1 T2 T3 T4`
(clamped, see the Eval file, so `ds4TableOK` holds for every data).

## The evaluator

For a sorted cell list `cells` (all `≥ 83`) of a label list with weighted sum `s` and `nf` prime
factors, `ds4AccN T1 T2 T3 T4 plus s nf cells = 10^8 + Σ (2^38 + 5·10^8 + value)` over the marks of one
to four positions with cell sum `< 362` (sure marks: `value = τ`; absent: `0`; straddle:
`max τ 0` / `min τ 0`). So `ds4Poly = acc mod 2^38 - 5·10^8 ⌊acc / 2^38⌋`.
A mark with `bs + j ≤ 362` is sure for every `s, nf`; only pairs with `bs = 361`, triples with
`bs ∈ {360, 361}` and quadruples with `bs ∈ {359, 360, 361}` need the status test (`ds4Bnd`).
-/

namespace Goldbach.DS4Sign

/- Kernel-only definitions (recursors): no compiled code is needed. -/
noncomputable section

local macro "nl(" n:num ")" : term => `(nat_lit $n)

/-- Field `i` of `T` (39 bits). -/
def ds4Dig (T i : Nat) : Nat := Nat.mod (Nat.shiftRight T (Nat.mul nl(39) i)) nl(549755813888)

/-- Entry `i` of a list (`0` past the end). -/
def ds4Nth (l : List Nat) : Nat → Nat :=
  @List.rec Nat (fun _ => Nat → Nat) (fun _ => nl(0))
    (fun x _ ih i => @Nat.rec (fun _ => Nat) x (fun j _ => ih j) i) l

/-- Field of a single (`T1`), a pair (row of `a`), a triple (row of `a`, `k3 = 113 (b - 83)`),
a quadruple (row of `a`, `k4 = 450 (b - 83) + 30 (c - 83)`). -/
def ds4F1 (T1 a : Nat) : Nat := ds4Dig T1 (Nat.sub a nl(83))
def ds4F2 (R b : Nat) : Nat := ds4Dig R (Nat.sub b nl(83))
def ds4F3 (R k3 c : Nat) : Nat := ds4Dig R (Nat.sub (Nat.add k3 c) nl(83))
def ds4F4 (R k4 d : Nat) : Nat := ds4Dig R (Nat.sub (Nat.add k4 d) nl(83))

/-- A mark with `bs + j ≥ 363` (and `bs ≤ 361`), field `dd`.
Sure iff `641 + bs ≤ 362 + s`; absent iff `362 + nf + s ≤ 641 + bs + j`; else straddle. -/
def ds4Bnd (plus : Bool) (s nf bs j dd acc : Nat) : Nat :=
  @Bool.rec (fun _ => Nat)
    (@Bool.rec (fun _ => Nat)
      (Nat.add acc (@Bool.rec (fun _ => Nat)
          (@Bool.rec (fun _ => Nat) dd nl(275377906944) (Nat.ble dd nl(275377906944)))
          (@Bool.rec (fun _ => Nat) nl(275377906944) dd (Nat.ble dd nl(275377906944)))
          plus))
      (Nat.add acc nl(275377906944))
      (Nat.ble (Nat.add (Nat.add nl(362) nf) s) (Nat.add (Nat.add nl(641) bs) j)))
    (Nat.add acc dd)
    (Nat.ble (Nat.add nl(641) bs) (Nat.add nl(362) s))

/-- Quadruples `(a, b, c, d)`, `d` over `l`; `R` is the row of `a`, `k4 = 450 (b - 83) + 30 (c - 83)`,
`bs = a + b + c`. Sure iff `bs + d ≤ 358`. -/
def ds4Go4 (R : Nat) (plus : Bool) (s nf k4 bs : Nat) (l : List Nat) : Nat → Nat :=
  @List.rec Nat (fun _ => Nat → Nat) (fun acc => acc)
    (fun d _ ih acc =>
      @Bool.rec (fun _ => Nat)
        (@Bool.rec (fun _ => Nat) acc
          (ih (ds4Bnd plus s nf (Nat.add bs d) nl(4) (ds4F4 R k4 d) acc))
          (Nat.blt (Nat.add bs d) nl(362)))
        (ih (Nat.add acc (ds4F4 R k4 d)))
        (Nat.ble (Nat.add bs d) nl(358))) l

/-- Triples `(a, b, c)`, `c` over `l`, each followed by its quadruples; `R3`, `R4` are the rows of
`a`, `k3 = 113 (b - 83)`, `k4b = 450 (b - 83)`, `bs = a + b`. Sure iff `bs + c ≤ 359`. -/
def ds4Go3 (R3 R4 : Nat) (plus : Bool) (s nf k3 k4b bs : Nat) (l : List Nat) : Nat → Nat :=
  @List.rec Nat (fun _ => Nat → Nat) (fun acc => acc)
    (fun c l' ih acc =>
      @Bool.rec (fun _ => Nat)
        (@Bool.rec (fun _ => Nat) acc
          (ih (ds4Bnd plus s nf (Nat.add bs c) nl(3) (ds4F3 R3 k3 c) acc))
          (Nat.blt (Nat.add bs c) nl(362)))
        (ih (ds4Go4 R4 plus s nf (Nat.add k4b (Nat.mul nl(30) (Nat.sub c nl(83)))) (Nat.add bs c) l'
          (Nat.add acc (ds4F3 R3 k3 c))))
        (Nat.ble (Nat.add bs c) nl(359))) l

/-- Pairs `(a, b)`, `b` over `l`, each followed by its triples; `R2` is the row of `a`.
Sure iff `a + b ≤ 360`. -/
def ds4Go2 (R2 : Nat) (T3 T4 : List Nat) (plus : Bool) (s nf a : Nat) (l : List Nat) : Nat → Nat :=
  @List.rec Nat (fun _ => Nat → Nat) (fun acc => acc)
    (fun b l' ih acc =>
      @Bool.rec (fun _ => Nat)
        (@Bool.rec (fun _ => Nat) acc
          (ih (ds4Bnd plus s nf (Nat.add a b) nl(2) (ds4F2 R2 b) acc))
          (Nat.blt (Nat.add a b) nl(362)))
        (ih (ds4Go3 (ds4Nth T3 (Nat.sub a nl(83))) (ds4Nth T4 (Nat.sub a nl(83))) plus s nf
          (Nat.mul nl(113) (Nat.sub b nl(83))) (Nat.mul nl(450) (Nat.sub b nl(83))) (Nat.add a b) l'
          (Nat.add acc (ds4F2 R2 b))))
        (Nat.ble (Nat.add a b) nl(360))) l

/-- Singles `a` over `l`, each followed by its pairs. -/
def ds4Go1 (T1 : Nat) (T2 T3 T4 : List Nat) (plus : Bool) (s nf : Nat) (l : List Nat) : Nat → Nat :=
  @List.rec Nat (fun _ => Nat → Nat) (fun acc => acc)
    (fun a l' ih acc =>
      @Bool.rec (fun _ => Nat) acc
        (ih (ds4Go2 (ds4Nth T2 (Nat.sub a nl(83))) T3 T4 plus s nf a l' (Nat.add acc (ds4F1 T1 a))))
        (Nat.blt a nl(362))) l

/-- The accumulator of a list: `10^8 + Σ` fields of the marks. -/
def ds4AccN (T1 : Nat) (T2 T3 T4 : List Nat) (plus : Bool) (s nf : Nat) (cells : List Nat) : Nat :=
  ds4Go1 T1 T2 T3 T4 plus s nf cells nl(100000000)

/-- The test of one list with weighted sum `s`, `nf` prime factors and `len` entries:
majorant `5·10^8 K ≤ P`, minorant `P ≤ 5·10^8 K` unless `nf = len ∈ {2, 5}` (squarefree, two or five
primes), where `acc = P + 2^38 K`. -/
def ds4TestN (T1 : Nat) (T2 T3 T4 : List Nat) (plus : Bool) (s nf len : Nat) (cells : List Nat) : Bool :=
  @Bool.rec (fun _ => Bool)
    (@Bool.rec (fun _ => Bool)
      (Nat.ble (Nat.mod (ds4AccN T1 T2 T3 T4 false s nf cells) nl(274877906944))
        (Nat.mul nl(500000000) (Nat.shiftRight (ds4AccN T1 T2 T3 T4 false s nf cells) nl(38))))
      true
      (@Bool.rec (fun _ => Bool) false
        (@Bool.rec (fun _ => Bool) (Nat.beq len nl(5)) true (Nat.beq len nl(2))) (Nat.beq nf len)))
    (Nat.ble (Nat.mul nl(500000000) (Nat.shiftRight (ds4AccN T1 T2 T3 T4 true s nf cells) nl(38)))
      (Nat.mod (ds4AccN T1 T2 T3 T4 true s nf cells) nl(274877906944)))
    plus

/-! ## Loops and the enumerator -/

/-- `f k` for all `lo ≤ k < hi` (descending from `hi - 1`; the loop variable is a literal). -/
def ds4Loop (f : Nat → Bool) (lo hi : Nat) : Bool :=
  @Nat.rec (fun _ => Bool) true
    (fun k ih => @Bool.rec (fun _ => Bool) (@Bool.rec (fun _ => Bool) false ih (f k)) true (Nat.blt k lo)) hi

/-- `Σ f k` over `lo ≤ k < hi`. -/
def ds4LoopSum (f : Nat → Nat) (lo hi : Nat) : Nat :=
  @Nat.rec (fun _ => Nat) nl(0)
    (fun k ih => @Bool.rec (fun _ => Nat) (Nat.add (f k) ih) nl(0) (Nat.blt k lo)) hi

/-- Append one cell. -/
def ds4Snoc (l : List Nat) (c : Nat) : List Nat :=
  @List.rec Nat (fun _ => List Nat) [c] (fun x _ ih => x :: ih) l

def ds4MinN (a b : Nat) : Nat := @Bool.rec (fun _ => Nat) b a (Nat.ble a b)
def ds4MaxN (a b : Nat) : Nat := @Bool.rec (fun _ => Nat) a b (Nat.ble a b)

/-- The prefix is a valid list (`2 ≤ len`, `641 < s + nf`) and passes the test. -/
def ds4Leaf (T1 : Nat) (T2 T3 T4 : List Nat) (plus : Bool) (s nf len : Nat) (cells : List Nat) : Bool :=
  @Bool.rec (fun _ => Bool) true (ds4TestN T1 T2 T3 T4 plus s nf len cells)
    (@Bool.rec (fun _ => Bool) false (Nat.blt nl(641) (Nat.add s nf)) (Nat.ble nl(2) len))

/-- Lowest cell of a next label with multiplicity `m` (`m ≥ 2` needs `c ≥ 181`). -/
def ds4LoM (lo m : Nat) : Nat := @Bool.rec (fun _ => Nat) (ds4MaxN lo nl(181)) lo (Nat.beq m nl(1))

/-- End of the cells after which another label fits: `c (m + 1) ≤ 640 - s`, `nf + m < 7`. -/
def ds4ExtHi (s nf m : Nat) : Nat :=
  @Bool.rec (fun _ => Nat) nl(0) (Nat.add (Nat.div (Nat.sub nl(640) s) (Nat.add m nl(1))) nl(1))
    (Nat.blt (Nat.add nf m) nl(7))

/-- Start of the cells that close a valid list: `c m ≥ 642 - nf - m - s` (and not below the
extendable range). -/
def ds4FinLo (lo s nf m : Nat) : Nat :=
  ds4MaxN (ds4MaxN (ds4LoM lo m) (ds4ExtHi s nf m))
    (Nat.div (Nat.sub (Nat.add (Nat.sub (Nat.sub (Nat.sub nl(642) nf) m) s) m) nl(1)) m)

/-- Children with multiplicity `m` and cell in `[clo, chi)`: cells in `[ds4LoM, ds4ExtHi)` and in
`[ds4FinLo, (640 - s)/m + 1)`. -/
def ds4Kids (ih : Nat → Nat → Nat → Nat → List Nat → Bool) (lo s nf len : Nat) (cells : List Nat)
    (clo chi m : Nat) : Bool :=
  @Bool.rec (fun _ => Bool) false
    (ds4Loop (fun c => ih c (Nat.add s (Nat.mul c m)) (Nat.add nf m) (Nat.add len nl(1)) (ds4Snoc cells c))
      (ds4MaxN (ds4FinLo lo s nf m) clo) (ds4MinN (Nat.add (Nat.div (Nat.sub nl(640) s) m) nl(1)) chi))
    (ds4Loop (fun c => ih c (Nat.add s (Nat.mul c m)) (Nat.add nf m) (Nat.add len nl(1)) (ds4Snoc cells c))
      (ds4MaxN (ds4LoM lo m) clo) (ds4MinN (ds4ExtHi s nf m) chi))

/-- Multiplicities `1 ≤ m < min (8 - nf) ((640 - s)/lo + 1)`. -/
def ds4MHi (lo s nf : Nat) : Nat := ds4MinN (Nat.sub nl(8) nf) (Nat.add (Nat.div (Nat.sub nl(640) s) lo) nl(1))

/-- All valid lists extending a prefix (cells `cells`, last cell `lo`, weighted sum `s`, `nf` prime
factors, `len` entries) by at most `fuel` labels pass the test. -/
def ds4Walk (T1 : Nat) (T2 T3 T4 : List Nat) (plus : Bool) (fuel : Nat) :
    Nat → Nat → Nat → Nat → List Nat → Bool :=
  @Nat.rec (fun _ => Nat → Nat → Nat → Nat → List Nat → Bool)
    (fun _ s nf len cells => ds4Leaf T1 T2 T3 T4 plus s nf len cells)
    (fun _ ih lo s nf len cells =>
      @Bool.rec (fun _ => Bool) false
        (ds4Loop (ds4Kids ih lo s nf len cells nl(0) nl(641)) nl(1) (ds4MHi lo s nf))
        (ds4Leaf T1 T2 T3 T4 plus s nf len cells)) fuel

/-- Multiplicities `m < ds4MTop c` are allowed for the cell `c` (`m ≥ 2` needs `c ≥ 181`). -/
def ds4MTop (c : Nat) : Nat := @Bool.rec (fun _ => Nat) nl(2) nl(8) (Nat.blt nl(180) c)

/-! ## Chunk checks (the statements of the data shards)

`ds4Chunk T1 T2 T3 T4 plus c1 c2 lo hi`: every valid list whose first two cells are `c1 ≤ c2` and whose
third cell lies in `[lo, hi)` passes; if `lo ≤ c2`, so do the lists of length two with cells
`c1, c2`. `ds4Chunk1 … c1 lo hi`: every valid list with first cell `c1` and second cell in `[lo, hi)`.
`ds4Chunk0 … lo hi`: every valid list with first cell in `[lo, hi)`. Join lemmas in
`DoubleSieve4SignAuxEnum.lean`; `ds4Chunk0 T1 T2 T3 T4 plus 83 641 = true` gives the sign certificate. -/

/-- The prefix `[(c1, m1), (c2, m2)]`: its own test if `lo ≤ c2`, and its children with third cell
in `[lo, hi)`. -/
def ds4Pre2 (T1 : Nat) (T2 T3 T4 : List Nat) (plus : Bool) (c1 c2 lo hi s nf : Nat) : Bool :=
  @Bool.rec (fun _ => Bool) false
    (ds4Loop (ds4Kids (ds4Walk T1 T2 T3 T4 plus nl(4)) c2 s nf nl(2) [c1, c2] lo hi) nl(1) (ds4MHi c2 s nf))
    (@Bool.rec (fun _ => Bool) true (ds4Leaf T1 T2 T3 T4 plus s nf nl(2) [c1, c2]) (Nat.ble lo c2))

def ds4Chunk (T1 : Nat) (T2 T3 T4 : List Nat) (plus : Bool) (c1 c2 lo hi : Nat) : Bool :=
  ds4Loop (fun m1 =>
    ds4Loop (fun m2 =>
      @Bool.rec (fun _ => Bool) true
        (ds4Pre2 T1 T2 T3 T4 plus c1 c2 lo hi (Nat.add (Nat.mul c1 m1) (Nat.mul c2 m2)) (Nat.add m1 m2))
        (Nat.blt (Nat.add (Nat.mul c1 m1) (Nat.mul c2 m2)) nl(641)))
      nl(1) (ds4MinN (Nat.sub nl(8) m1) (ds4MTop c2)))
    nl(1) (ds4MTop c1)

def ds4Chunk1 (T1 : Nat) (T2 T3 T4 : List Nat) (plus : Bool) (c1 lo hi : Nat) : Bool :=
  ds4Loop (fun c2 => ds4Chunk T1 T2 T3 T4 plus c1 c2 c2 nl(641)) lo (ds4MinN hi (Nat.sub nl(641) c1))

def ds4Chunk0 (T1 : Nat) (T2 T3 T4 : List Nat) (plus : Bool) (lo hi : Nat) : Bool :=
  ds4Loop (fun c1 => ds4Chunk1 T1 T2 T3 T4 plus c1 c1 nl(641)) lo (ds4MinN hi nl(321))

/-! ## Well-formed tables -/

/-- `2^38 ≤ field ≤ 2^38 + 10^9` for the fields `0, …, n - 1` of `T`. -/
def ds4WordWF (T n : Nat) : Bool :=
  ds4Loop (fun i => @Bool.rec (fun _ => Bool) false (Nat.ble (ds4Dig T i) nl(275877906944))
    (Nat.ble nl(274877906944) (ds4Dig T i))) nl(0) n

/-- All fields read by the evaluator are well formed. -/
def ds4TabWF (T1 : Nat) (T2 T3 T4 : List Nat) : Bool :=
  @Bool.rec (fun _ => Bool) false
    (@Bool.rec (fun _ => Bool) false
      (@Bool.rec (fun _ => Bool) false
        (ds4Loop (fun r => ds4WordWF (ds4Nth T4 r) nl(4500)) nl(0) nl(8))
        (ds4Loop (fun r => ds4WordWF (ds4Nth T3 r) nl(6441)) nl(0) nl(38)))
      (ds4Loop (fun r => ds4WordWF (ds4Nth T2 r) nl(196)) nl(0) nl(98)))
    (ds4WordWF T1 nl(279))

/-! ## Overshoot terms of `ds4RMassK` (per-list ceilings at scale `10^30`) -/

/-- `count x l`. -/
def ds4Cnt (x : Nat) (l : List Nat) : Nat :=
  @List.rec Nat (fun _ => Nat) nl(0)
    (fun y _ ih => @Bool.rec (fun _ => Nat) ih (Nat.add ih nl(1)) (Nat.beq y x)) l

/-- `dsSym` (product of the factorials of the multiplicities), via `dsSym (x :: l) = (count x l + 1) dsSym l`. -/
def ds4SymN (l : List Nat) : Nat :=
  @List.rec Nat (fun _ => Nat) nl(1) (fun x l' ih => Nat.mul (Nat.add (ds4Cnt x l') nl(1)) ih) l

def ds4ProdN (l : List Nat) : Nat :=
  @List.rec Nat (fun _ => Nat) nl(1) (fun x _ ih => Nat.mul x ih) l

def ds4SumN (l : List Nat) : Nat :=
  @List.rec Nat (fun _ => Nat) nl(0) (fun x _ ih => Nat.add x ih) l

/-- `l.map (· + 1)`. -/
def ds4MapSucc (l : List Nat) : List Nat :=
  @List.rec Nat (fun _ => List Nat) [] (fun x _ ih => Nat.add x nl(1) :: ih) l

/-- `(e₀, …, e₅)` of a list (elementary symmetric polynomials), as `ds4Esym`. -/
def ds4EsV (c : List Nat) : Nat × Nat × Nat × Nat × Nat × Nat :=
  @List.rec Nat (fun _ => Nat × Nat × Nat × Nat × Nat × Nat) (nl(1), nl(0), nl(0), nl(0), nl(0), nl(0))
    (fun a _ ih => (nl(1), Nat.add ih.2.1 (Nat.mul a ih.1), Nat.add ih.2.2.1 (Nat.mul a ih.2.1),
      Nat.add ih.2.2.2.1 (Nat.mul a ih.2.2.1), Nat.add ih.2.2.2.2.1 (Nat.mul a ih.2.2.2.1),
      Nat.add ih.2.2.2.2.2 (Nat.mul a ih.2.2.2.2.1))) c

/-- `24 · dsIH5 σ`. -/
def ds4IHN (σ : Nat) : Nat :=
  @Bool.rec (fun _ => Nat)
    (@Bool.rec (fun _ => Nat) nl(0) nl(11) (@Bool.rec (fun _ => Bool) (Nat.beq σ nl(3)) true (Nat.beq σ nl(2))))
    nl(1) (@Bool.rec (fun _ => Bool) (Nat.beq σ nl(4)) true (Nat.beq σ nl(1)))

/-- `⌈x / D⌉`. -/
def ds4CeilDiv (x D : Nat) : Nat := Nat.div (Nat.sub (Nat.add x D) nl(1)) D

/-- `max (ds4Poly τ false (b.map (·, 1))) 0` for the `k` cells `b` (sorted): from the accumulator. -/
def ds4RVal (T1 : Nat) (T2 T3 T4 : List Nat) (k : Nat) (b : List Nat) : Nat :=
  Nat.sub (Nat.mod (ds4AccN T1 T2 T3 T4 false (ds4SumN b) k b) nl(274877906944))
    (Nat.mul nl(500000000) (Nat.shiftRight (ds4AccN T1 T2 T3 T4 false (ds4SumN b) k b) nl(38)))

/-- `⌈10^22 · 641 · r · w · num / (wd · k · pb · pc · sy)⌉`, the ceiling at scale `10^30` of
`r/10^8 · 641 · (w/wd) · (num/k) / (pb · pc · sy)`. -/
def ds4RTermG (k w wd r pb pc sy num : Nat) : Nat :=
  ds4CeilDiv (Nat.mul (Nat.mul nl(641) (Nat.pow nl(10) nl(22))) (Nat.mul r (Nat.mul w num)))
    (Nat.mul wd (Nat.mul k (Nat.mul pb (Nat.mul pc sy))))

/-- Ceiling of the term of `ds4RMassK τ 5` at the five cells `b` (sorted, sum in `[637, 640]`):
`w = 24 · IH₅ (641 - Σ b)`, `num = 5 e₅ + σ e₃ - σ e₄` with `σ = 641 - Σ b` and `e_j = e_j (b + 1)`. -/
def ds4RTerm5 (T1 : Nat) (T2 T3 T4 : List Nat) (b : List Nat) : Nat :=
  ds4RTermG nl(5) (ds4IHN (Nat.sub nl(641) (ds4SumN b))) nl(24) (ds4RVal T1 T2 T3 T4 nl(5) b)
    (ds4ProdN b) (ds4ProdN (ds4MapSucc b)) (ds4SymN b)
    (Nat.sub (Nat.add (Nat.mul nl(5) (ds4EsV (ds4MapSucc b)).2.2.2.2.2)
        (Nat.mul (Nat.sub nl(641) (ds4SumN b)) (ds4EsV (ds4MapSucc b)).2.2.2.1))
      (Nat.mul (Nat.sub nl(641) (ds4SumN b)) (ds4EsV (ds4MapSucc b)).2.2.2.2.1))

/-- Ceiling of the term of `ds4RMassK τ 2` at the two cells `b` (sorted, sum `640`):
`w = [σ = 1]`, `num = 2 e₂ + σ e₀ - σ e₁`. -/
def ds4RTerm2 (T1 : Nat) (T2 T3 T4 : List Nat) (b : List Nat) : Nat :=
  ds4RTermG nl(2) (@Bool.rec (fun _ => Nat) nl(0) nl(1) (Nat.beq (Nat.sub nl(641) (ds4SumN b)) nl(1)))
    nl(1) (ds4RVal T1 T2 T3 T4 nl(2) b)
    (ds4ProdN b) (ds4ProdN (ds4MapSucc b)) (ds4SymN b)
    (Nat.sub (Nat.add (Nat.mul nl(2) (ds4EsV (ds4MapSucc b)).2.2.1)
        (Nat.mul (Nat.sub nl(641) (ds4SumN b)) (ds4EsV (ds4MapSucc b)).1))
      (Nat.mul (Nat.sub nl(641) (ds4SumN b)) (ds4EsV (ds4MapSucc b)).2.1))

/-- Mirror of `dsBoxesBetween k lo smin smax`, summing `g (pre ++ box)`. -/
def ds4BoxSum (g : List Nat → Nat) (k : Nat) : Nat → Nat → Nat → List Nat → Nat :=
  @Nat.rec (fun _ => Nat → Nat → Nat → List Nat → Nat)
    (fun _ smin _ pre => @Bool.rec (fun _ => Nat) nl(0) (g pre) (Nat.beq smin nl(0)))
    (fun k ih lo smin smax pre =>
      ds4LoopSum (fun b => ih b (Nat.sub smin b) (Nat.sub smax b) (ds4Snoc pre b))
        lo (Nat.add (Nat.div smax (Nat.add k nl(1))) nl(1))) k

/-- Overshoot chunk (five cells): `Σ ds4RTerm5` over the boxes `[b1, b2, …]` with `b2 ∈ [lo, hi)`
(the sum of the cells lies in `[637, 640]`). -/
def ds4RChunk (T1 : Nat) (T2 T3 T4 : List Nat) (b1 lo hi : Nat) : Nat :=
  ds4LoopSum (fun b2 => ds4BoxSum (ds4RTerm5 T1 T2 T3 T4) nl(3) b2 (Nat.sub (Nat.sub nl(637) b1) b2)
      (Nat.sub (Nat.sub nl(640) b1) b2) [b1, b2])
    lo (ds4MinN hi (Nat.add (Nat.div (Nat.sub nl(640) b1) nl(4)) nl(1)))

/-- Overshoot sum over the five-cell boxes with first cell in `[lo, hi)` (`b1 ≤ 128`). -/
def ds4RChunk0 (T1 : Nat) (T2 T3 T4 : List Nat) (lo hi : Nat) : Nat :=
  ds4LoopSum (fun b1 => ds4RChunk T1 T2 T3 T4 b1 b1 nl(641)) lo (ds4MinN hi nl(129))

/-- Overshoot sum of the two-cell boxes (`b1 + b2 = 640`, `b1 ≤ 320`): a single chunk. -/
def ds4RChunk2 (T1 : Nat) (T2 T3 T4 : List Nat) : Nat :=
  ds4BoxSum (ds4RTerm2 T1 T2 T3 T4) nl(2) nl(83) nl(640) nl(640) []

end

end Goldbach.DS4Sign
