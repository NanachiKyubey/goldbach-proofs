/-!
# Double sieve 3 sign certificate: the kernel-facing computations (no imports)

Everything the data shards evaluate with `decide +kernel` lives here, on natural numbers only and
without any import, so a shard needs only this file and the table data. The soundness against the
frozen definitions of `Goldbach/DoubleSieve3Defs.lean` is proved in `DoubleSieve3SignAuxEval.lean`
(evaluator = `ds3Poly`), `DoubleSieve3SignAuxEnum.lean` (the chunk checks cover every `ds3Valid`
list), `DoubleSieve3SignAuxMass.lean`, `DoubleSieve3SignAuxMassTerm.lean` (overshoot terms of `ds3RMassK`) and
`DoubleSieve3Sign.lean` (interfaces and full specification of the certificate shards).

The functions are written with the recursors `Nat.rec`, `List.rec`, `Bool.rec` and the primitive
operations `Nat.add`, `Nat.mul`, `Nat.sub`, `Nat.div`, `Nat.mod`, `Nat.shiftRight`, `Nat.ble`,
`Nat.blt`, `Nat.beq` (all GMP-accelerated in the kernel) on raw literals: no instance unfolding,
no `match` compilation, no `brecOn`.

## Storage format of a table (`T1 : ℕ`, `T2 T3 T4 : List ℕ`)

Words of 39-bit fields, `ds3Dig T i = ⌊T / 2^(39 i)⌋ mod 2^39`. The field of an eligible sorted cell
list `b` (length 1 to 4, cells `≥ 68`, sum `≤ 295`) is `2^38 + 5·10^8 + τ b`, with `x = c - 68`:

* singles `[a]`: field `x_a` of `T1` (228 fields);
* pairs `[a, b]`, `a ≤ b`: field `x_b` of the row `x_a` of `T2` (80 rows of 160 fields);
* triples `[a, b, c]`: field `92 x_b + x_c` of the row `x_a` of `T3` (31 rows of 4232 fields);
* quadruples `[a, b, c, d]`: field `288 x_b + 24 x_c + x_d` of the row `x_a` of `T4` (6 rows of 2304 fields).

The neutral field (entry `0`, and every slot that is not eligible) is `2^38 + 5·10^8 = 275377906944`.
`ds3TabWF` checks `2^38 ≤ field ≤ 2^38 + 10^9` on all slots; the table is `ds3TableOf T1 T2 T3 T4`
(clamped, see the Eval file, so `ds3TableOK` holds for every data).

## The evaluator

For a sorted cell list `cells` (all `≥ 68`) of a label list with weighted sum `s` and `nf` prime
factors, `ds3AccN T1 T2 T3 T4 plus s nf cells = 10^8 + Σ (2^38 + 5·10^8 + value)` over the marks of one
to four positions with cell sum `< 296` (sure marks: `value = τ`; absent: `0`; straddle:
`max τ 0` / `min τ 0`). So `ds3Poly = acc mod 2^38 - 5·10^8 ⌊acc / 2^38⌋`.
A mark with `bs + j ≤ 296` is sure for every `s, nf`; only pairs with `bs = 295`, triples with
`bs ∈ {294, 295}` and quadruples with `bs ∈ {293, 294, 295}` need the status test (`ds3Bnd`).
-/

namespace Goldbach.DS3Sign

/- Kernel-only definitions (recursors): no compiled code is needed. -/
noncomputable section

local macro "nl(" n:num ")" : term => `(nat_lit $n)

/-- Field `i` of `T` (39 bits). -/
def ds3Dig (T i : Nat) : Nat := Nat.mod (Nat.shiftRight T (Nat.mul nl(39) i)) nl(549755813888)

/-- Entry `i` of a list (`0` past the end). -/
def ds3Nth (l : List Nat) : Nat → Nat :=
  @List.rec Nat (fun _ => Nat → Nat) (fun _ => nl(0))
    (fun x _ ih i => @Nat.rec (fun _ => Nat) x (fun j _ => ih j) i) l

/-- Field of a single (`T1`), a pair (row of `a`), a triple (row of `a`, `k3 = 92 (b - 68)`),
a quadruple (row of `a`, `k4 = 288 (b - 68) + 24 (c - 68)`). -/
def ds3F1 (T1 a : Nat) : Nat := ds3Dig T1 (Nat.sub a nl(68))
def ds3F2 (R b : Nat) : Nat := ds3Dig R (Nat.sub b nl(68))
def ds3F3 (R k3 c : Nat) : Nat := ds3Dig R (Nat.sub (Nat.add k3 c) nl(68))
def ds3F4 (R k4 d : Nat) : Nat := ds3Dig R (Nat.sub (Nat.add k4 d) nl(68))

/-- A mark with `bs + j ≥ 297` (and `bs ≤ 295`), field `dd`.
Sure iff `524 + bs ≤ 296 + s`; absent iff `296 + nf + s ≤ 524 + bs + j`; else straddle. -/
def ds3Bnd (plus : Bool) (s nf bs j dd acc : Nat) : Nat :=
  @Bool.rec (fun _ => Nat)
    (@Bool.rec (fun _ => Nat)
      (Nat.add acc (@Bool.rec (fun _ => Nat)
          (@Bool.rec (fun _ => Nat) dd nl(275377906944) (Nat.ble dd nl(275377906944)))
          (@Bool.rec (fun _ => Nat) nl(275377906944) dd (Nat.ble dd nl(275377906944)))
          plus))
      (Nat.add acc nl(275377906944))
      (Nat.ble (Nat.add (Nat.add nl(296) nf) s) (Nat.add (Nat.add nl(524) bs) j)))
    (Nat.add acc dd)
    (Nat.ble (Nat.add nl(524) bs) (Nat.add nl(296) s))

/-- Quadruples `(a, b, c, d)`, `d` over `l`; `R` is the row of `a`, `k4 = 288 (b - 68) + 24 (c - 68)`,
`bs = a + b + c`. Sure iff `bs + d ≤ 292`. -/
def ds3Go4 (R : Nat) (plus : Bool) (s nf k4 bs : Nat) (l : List Nat) : Nat → Nat :=
  @List.rec Nat (fun _ => Nat → Nat) (fun acc => acc)
    (fun d _ ih acc =>
      @Bool.rec (fun _ => Nat)
        (@Bool.rec (fun _ => Nat) acc
          (ih (ds3Bnd plus s nf (Nat.add bs d) nl(4) (ds3F4 R k4 d) acc))
          (Nat.blt (Nat.add bs d) nl(296)))
        (ih (Nat.add acc (ds3F4 R k4 d)))
        (Nat.ble (Nat.add bs d) nl(292))) l

/-- Triples `(a, b, c)`, `c` over `l`, each followed by its quadruples; `R3`, `R4` are the rows of
`a`, `k3 = 92 (b - 68)`, `k4b = 288 (b - 68)`, `bs = a + b`. Sure iff `bs + c ≤ 293`. -/
def ds3Go3 (R3 R4 : Nat) (plus : Bool) (s nf k3 k4b bs : Nat) (l : List Nat) : Nat → Nat :=
  @List.rec Nat (fun _ => Nat → Nat) (fun acc => acc)
    (fun c l' ih acc =>
      @Bool.rec (fun _ => Nat)
        (@Bool.rec (fun _ => Nat) acc
          (ih (ds3Bnd plus s nf (Nat.add bs c) nl(3) (ds3F3 R3 k3 c) acc))
          (Nat.blt (Nat.add bs c) nl(296)))
        (ih (ds3Go4 R4 plus s nf (Nat.add k4b (Nat.mul nl(24) (Nat.sub c nl(68)))) (Nat.add bs c) l'
          (Nat.add acc (ds3F3 R3 k3 c))))
        (Nat.ble (Nat.add bs c) nl(293))) l

/-- Pairs `(a, b)`, `b` over `l`, each followed by its triples; `R2` is the row of `a`.
Sure iff `a + b ≤ 294`. -/
def ds3Go2 (R2 : Nat) (T3 T4 : List Nat) (plus : Bool) (s nf a : Nat) (l : List Nat) : Nat → Nat :=
  @List.rec Nat (fun _ => Nat → Nat) (fun acc => acc)
    (fun b l' ih acc =>
      @Bool.rec (fun _ => Nat)
        (@Bool.rec (fun _ => Nat) acc
          (ih (ds3Bnd plus s nf (Nat.add a b) nl(2) (ds3F2 R2 b) acc))
          (Nat.blt (Nat.add a b) nl(296)))
        (ih (ds3Go3 (ds3Nth T3 (Nat.sub a nl(68))) (ds3Nth T4 (Nat.sub a nl(68))) plus s nf
          (Nat.mul nl(92) (Nat.sub b nl(68))) (Nat.mul nl(288) (Nat.sub b nl(68))) (Nat.add a b) l'
          (Nat.add acc (ds3F2 R2 b))))
        (Nat.ble (Nat.add a b) nl(294))) l

/-- Singles `a` over `l`, each followed by its pairs. -/
def ds3Go1 (T1 : Nat) (T2 T3 T4 : List Nat) (plus : Bool) (s nf : Nat) (l : List Nat) : Nat → Nat :=
  @List.rec Nat (fun _ => Nat → Nat) (fun acc => acc)
    (fun a l' ih acc =>
      @Bool.rec (fun _ => Nat) acc
        (ih (ds3Go2 (ds3Nth T2 (Nat.sub a nl(68))) T3 T4 plus s nf a l' (Nat.add acc (ds3F1 T1 a))))
        (Nat.blt a nl(296))) l

/-- The accumulator of a list: `10^8 + Σ` fields of the marks. -/
def ds3AccN (T1 : Nat) (T2 T3 T4 : List Nat) (plus : Bool) (s nf : Nat) (cells : List Nat) : Nat :=
  ds3Go1 T1 T2 T3 T4 plus s nf cells nl(100000000)

/-- The test of one list with weighted sum `s`, `nf` prime factors and `len` entries:
majorant `5·10^8 K ≤ P`, minorant `P ≤ 5·10^8 K` unless `nf = len ∈ {2, 5}` (squarefree, two or five
primes), where `acc = P + 2^38 K`. -/
def ds3TestN (T1 : Nat) (T2 T3 T4 : List Nat) (plus : Bool) (s nf len : Nat) (cells : List Nat) : Bool :=
  @Bool.rec (fun _ => Bool)
    (@Bool.rec (fun _ => Bool)
      (Nat.ble (Nat.mod (ds3AccN T1 T2 T3 T4 false s nf cells) nl(274877906944))
        (Nat.mul nl(500000000) (Nat.shiftRight (ds3AccN T1 T2 T3 T4 false s nf cells) nl(38))))
      true
      (@Bool.rec (fun _ => Bool) false
        (@Bool.rec (fun _ => Bool) (Nat.beq len nl(5)) true (Nat.beq len nl(2))) (Nat.beq nf len)))
    (Nat.ble (Nat.mul nl(500000000) (Nat.shiftRight (ds3AccN T1 T2 T3 T4 true s nf cells) nl(38)))
      (Nat.mod (ds3AccN T1 T2 T3 T4 true s nf cells) nl(274877906944)))
    plus

/-! ## Loops and the enumerator -/

/-- `f k` for all `lo ≤ k < hi` (descending from `hi - 1`; the loop variable is a literal). -/
def ds3Loop (f : Nat → Bool) (lo hi : Nat) : Bool :=
  @Nat.rec (fun _ => Bool) true
    (fun k ih => @Bool.rec (fun _ => Bool) (@Bool.rec (fun _ => Bool) false ih (f k)) true (Nat.blt k lo)) hi

/-- `Σ f k` over `lo ≤ k < hi`. -/
def ds3LoopSum (f : Nat → Nat) (lo hi : Nat) : Nat :=
  @Nat.rec (fun _ => Nat) nl(0)
    (fun k ih => @Bool.rec (fun _ => Nat) (Nat.add (f k) ih) nl(0) (Nat.blt k lo)) hi

/-- Append one cell. -/
def ds3Snoc (l : List Nat) (c : Nat) : List Nat :=
  @List.rec Nat (fun _ => List Nat) [c] (fun x _ ih => x :: ih) l

def ds3MinN (a b : Nat) : Nat := @Bool.rec (fun _ => Nat) b a (Nat.ble a b)
def ds3MaxN (a b : Nat) : Nat := @Bool.rec (fun _ => Nat) a b (Nat.ble a b)

/-- The prefix is a valid list (`2 ≤ len`, `524 < s + nf`) and passes the test. -/
def ds3Leaf (T1 : Nat) (T2 T3 T4 : List Nat) (plus : Bool) (s nf len : Nat) (cells : List Nat) : Bool :=
  @Bool.rec (fun _ => Bool) true (ds3TestN T1 T2 T3 T4 plus s nf len cells)
    (@Bool.rec (fun _ => Bool) false (Nat.blt nl(524) (Nat.add s nf)) (Nat.ble nl(2) len))

/-- Lowest cell of a next label with multiplicity `m` (`m ≥ 2` needs `c ≥ 148`). -/
def ds3LoM (lo m : Nat) : Nat := @Bool.rec (fun _ => Nat) (ds3MaxN lo nl(148)) lo (Nat.beq m nl(1))

/-- End of the cells after which another label fits: `c (m + 1) ≤ 523 - s`, `nf + m < 7`. -/
def ds3ExtHi (s nf m : Nat) : Nat :=
  @Bool.rec (fun _ => Nat) nl(0) (Nat.add (Nat.div (Nat.sub nl(523) s) (Nat.add m nl(1))) nl(1))
    (Nat.blt (Nat.add nf m) nl(7))

/-- Start of the cells that close a valid list: `c m ≥ 525 - nf - m - s` (and not below the
extendable range). -/
def ds3FinLo (lo s nf m : Nat) : Nat :=
  ds3MaxN (ds3MaxN (ds3LoM lo m) (ds3ExtHi s nf m))
    (Nat.div (Nat.sub (Nat.add (Nat.sub (Nat.sub (Nat.sub nl(525) nf) m) s) m) nl(1)) m)

/-- Children with multiplicity `m` and cell in `[clo, chi)`: cells in `[ds3LoM, ds3ExtHi)` and in
`[ds3FinLo, (523 - s)/m + 1)`. -/
def ds3Kids (ih : Nat → Nat → Nat → Nat → List Nat → Bool) (lo s nf len : Nat) (cells : List Nat)
    (clo chi m : Nat) : Bool :=
  @Bool.rec (fun _ => Bool) false
    (ds3Loop (fun c => ih c (Nat.add s (Nat.mul c m)) (Nat.add nf m) (Nat.add len nl(1)) (ds3Snoc cells c))
      (ds3MaxN (ds3FinLo lo s nf m) clo) (ds3MinN (Nat.add (Nat.div (Nat.sub nl(523) s) m) nl(1)) chi))
    (ds3Loop (fun c => ih c (Nat.add s (Nat.mul c m)) (Nat.add nf m) (Nat.add len nl(1)) (ds3Snoc cells c))
      (ds3MaxN (ds3LoM lo m) clo) (ds3MinN (ds3ExtHi s nf m) chi))

/-- Multiplicities `1 ≤ m < min (8 - nf) ((523 - s)/lo + 1)`. -/
def ds3MHi (lo s nf : Nat) : Nat := ds3MinN (Nat.sub nl(8) nf) (Nat.add (Nat.div (Nat.sub nl(523) s) lo) nl(1))

/-- All valid lists extending a prefix (cells `cells`, last cell `lo`, weighted sum `s`, `nf` prime
factors, `len` entries) by at most `fuel` labels pass the test. -/
def ds3Walk (T1 : Nat) (T2 T3 T4 : List Nat) (plus : Bool) (fuel : Nat) :
    Nat → Nat → Nat → Nat → List Nat → Bool :=
  @Nat.rec (fun _ => Nat → Nat → Nat → Nat → List Nat → Bool)
    (fun _ s nf len cells => ds3Leaf T1 T2 T3 T4 plus s nf len cells)
    (fun _ ih lo s nf len cells =>
      @Bool.rec (fun _ => Bool) false
        (ds3Loop (ds3Kids ih lo s nf len cells nl(0) nl(524)) nl(1) (ds3MHi lo s nf))
        (ds3Leaf T1 T2 T3 T4 plus s nf len cells)) fuel

/-- Multiplicities `m < ds3MTop c` are allowed for the cell `c` (`m ≥ 2` needs `c ≥ 148`). -/
def ds3MTop (c : Nat) : Nat := @Bool.rec (fun _ => Nat) nl(2) nl(8) (Nat.blt nl(147) c)

/-! ## Chunk checks (the statements of the data shards)

`ds3Chunk T1 T2 T3 T4 plus c1 c2 lo hi`: every valid list whose first two cells are `c1 ≤ c2` and whose
third cell lies in `[lo, hi)` passes; if `lo ≤ c2`, so do the lists of length two with cells
`c1, c2`. `ds3Chunk1 … c1 lo hi`: every valid list with first cell `c1` and second cell in `[lo, hi)`.
`ds3Chunk0 … lo hi`: every valid list with first cell in `[lo, hi)`. Join lemmas in
`DoubleSieve3SignAuxEnum.lean`; `ds3Chunk0 T1 T2 T3 T4 plus 68 524 = true` gives the sign certificate. -/

/-- The prefix `[(c1, m1), (c2, m2)]`: its own test if `lo ≤ c2`, and its children with third cell
in `[lo, hi)`. -/
def ds3Pre2 (T1 : Nat) (T2 T3 T4 : List Nat) (plus : Bool) (c1 c2 lo hi s nf : Nat) : Bool :=
  @Bool.rec (fun _ => Bool) false
    (ds3Loop (ds3Kids (ds3Walk T1 T2 T3 T4 plus nl(4)) c2 s nf nl(2) [c1, c2] lo hi) nl(1) (ds3MHi c2 s nf))
    (@Bool.rec (fun _ => Bool) true (ds3Leaf T1 T2 T3 T4 plus s nf nl(2) [c1, c2]) (Nat.ble lo c2))

def ds3Chunk (T1 : Nat) (T2 T3 T4 : List Nat) (plus : Bool) (c1 c2 lo hi : Nat) : Bool :=
  ds3Loop (fun m1 =>
    ds3Loop (fun m2 =>
      @Bool.rec (fun _ => Bool) true
        (ds3Pre2 T1 T2 T3 T4 plus c1 c2 lo hi (Nat.add (Nat.mul c1 m1) (Nat.mul c2 m2)) (Nat.add m1 m2))
        (Nat.blt (Nat.add (Nat.mul c1 m1) (Nat.mul c2 m2)) nl(524)))
      nl(1) (ds3MinN (Nat.sub nl(8) m1) (ds3MTop c2)))
    nl(1) (ds3MTop c1)

def ds3Chunk1 (T1 : Nat) (T2 T3 T4 : List Nat) (plus : Bool) (c1 lo hi : Nat) : Bool :=
  ds3Loop (fun c2 => ds3Chunk T1 T2 T3 T4 plus c1 c2 c2 nl(524)) lo (ds3MinN hi (Nat.sub nl(524) c1))

def ds3Chunk0 (T1 : Nat) (T2 T3 T4 : List Nat) (plus : Bool) (lo hi : Nat) : Bool :=
  ds3Loop (fun c1 => ds3Chunk1 T1 T2 T3 T4 plus c1 c1 nl(524)) lo (ds3MinN hi nl(262))

/-! ## Well-formed tables -/

/-- `2^38 ≤ field ≤ 2^38 + 10^9` for the fields `0, …, n - 1` of `T`. -/
def ds3WordWF (T n : Nat) : Bool :=
  ds3Loop (fun i => @Bool.rec (fun _ => Bool) false (Nat.ble (ds3Dig T i) nl(275877906944))
    (Nat.ble nl(274877906944) (ds3Dig T i))) nl(0) n

/-- All fields read by the evaluator are well formed. -/
def ds3TabWF (T1 : Nat) (T2 T3 T4 : List Nat) : Bool :=
  @Bool.rec (fun _ => Bool) false
    (@Bool.rec (fun _ => Bool) false
      (@Bool.rec (fun _ => Bool) false
        (ds3Loop (fun r => ds3WordWF (ds3Nth T4 r) nl(2304)) nl(0) nl(6))
        (ds3Loop (fun r => ds3WordWF (ds3Nth T3 r) nl(4232)) nl(0) nl(31)))
      (ds3Loop (fun r => ds3WordWF (ds3Nth T2 r) nl(160)) nl(0) nl(80)))
    (ds3WordWF T1 nl(228))

/-! ## Overshoot terms of `ds3RMassK` (per-list ceilings at scale `10^30`) -/

/-- `count x l`. -/
def ds3Cnt (x : Nat) (l : List Nat) : Nat :=
  @List.rec Nat (fun _ => Nat) nl(0)
    (fun y _ ih => @Bool.rec (fun _ => Nat) ih (Nat.add ih nl(1)) (Nat.beq y x)) l

/-- `dsSym` (product of the factorials of the multiplicities), via `dsSym (x :: l) = (count x l + 1) dsSym l`. -/
def ds3SymN (l : List Nat) : Nat :=
  @List.rec Nat (fun _ => Nat) nl(1) (fun x l' ih => Nat.mul (Nat.add (ds3Cnt x l') nl(1)) ih) l

def ds3ProdN (l : List Nat) : Nat :=
  @List.rec Nat (fun _ => Nat) nl(1) (fun x _ ih => Nat.mul x ih) l

def ds3SumN (l : List Nat) : Nat :=
  @List.rec Nat (fun _ => Nat) nl(0) (fun x _ ih => Nat.add x ih) l

/-- `l.map (· + 1)`. -/
def ds3MapSucc (l : List Nat) : List Nat :=
  @List.rec Nat (fun _ => List Nat) [] (fun x _ ih => Nat.add x nl(1) :: ih) l

/-- `(e₀, …, e₅)` of a list (elementary symmetric polynomials), as `ds3Esym`. -/
def ds3EsV (c : List Nat) : Nat × Nat × Nat × Nat × Nat × Nat :=
  @List.rec Nat (fun _ => Nat × Nat × Nat × Nat × Nat × Nat) (nl(1), nl(0), nl(0), nl(0), nl(0), nl(0))
    (fun a _ ih => (nl(1), Nat.add ih.2.1 (Nat.mul a ih.1), Nat.add ih.2.2.1 (Nat.mul a ih.2.1),
      Nat.add ih.2.2.2.1 (Nat.mul a ih.2.2.1), Nat.add ih.2.2.2.2.1 (Nat.mul a ih.2.2.2.1),
      Nat.add ih.2.2.2.2.2 (Nat.mul a ih.2.2.2.2.1))) c

/-- `24 · dsIH5 σ`. -/
def ds3IHN (σ : Nat) : Nat :=
  @Bool.rec (fun _ => Nat)
    (@Bool.rec (fun _ => Nat) nl(0) nl(11) (@Bool.rec (fun _ => Bool) (Nat.beq σ nl(3)) true (Nat.beq σ nl(2))))
    nl(1) (@Bool.rec (fun _ => Bool) (Nat.beq σ nl(4)) true (Nat.beq σ nl(1)))

/-- `⌈x / D⌉`. -/
def ds3CeilDiv (x D : Nat) : Nat := Nat.div (Nat.sub (Nat.add x D) nl(1)) D

/-- `max (ds3Poly τ false (b.map (·, 1))) 0` for the `k` cells `b` (sorted): from the accumulator. -/
def ds3RVal (T1 : Nat) (T2 T3 T4 : List Nat) (k : Nat) (b : List Nat) : Nat :=
  Nat.sub (Nat.mod (ds3AccN T1 T2 T3 T4 false (ds3SumN b) k b) nl(274877906944))
    (Nat.mul nl(500000000) (Nat.shiftRight (ds3AccN T1 T2 T3 T4 false (ds3SumN b) k b) nl(38)))

/-- `⌈10^22 · 524 · r · w · num / (wd · k · pb · pc · sy)⌉`, the ceiling at scale `10^30` of
`r/10^8 · 524 · (w/wd) · (num/k) / (pb · pc · sy)`. -/
def ds3RTermG (k w wd r pb pc sy num : Nat) : Nat :=
  ds3CeilDiv (Nat.mul (Nat.mul nl(524) (Nat.pow nl(10) nl(22))) (Nat.mul r (Nat.mul w num)))
    (Nat.mul wd (Nat.mul k (Nat.mul pb (Nat.mul pc sy))))

/-- Ceiling of the term of `ds3RMassK τ 5` at the five cells `b` (sorted, sum in `[520, 523]`):
`w = 24 · IH₅ (524 - Σ b)`, `num = 5 e₅ + σ e₃ - σ e₄` with `σ = 524 - Σ b` and `e_j = e_j (b + 1)`. -/
def ds3RTerm5 (T1 : Nat) (T2 T3 T4 : List Nat) (b : List Nat) : Nat :=
  ds3RTermG nl(5) (ds3IHN (Nat.sub nl(524) (ds3SumN b))) nl(24) (ds3RVal T1 T2 T3 T4 nl(5) b)
    (ds3ProdN b) (ds3ProdN (ds3MapSucc b)) (ds3SymN b)
    (Nat.sub (Nat.add (Nat.mul nl(5) (ds3EsV (ds3MapSucc b)).2.2.2.2.2)
        (Nat.mul (Nat.sub nl(524) (ds3SumN b)) (ds3EsV (ds3MapSucc b)).2.2.2.1))
      (Nat.mul (Nat.sub nl(524) (ds3SumN b)) (ds3EsV (ds3MapSucc b)).2.2.2.2.1))

/-- Ceiling of the term of `ds3RMassK τ 2` at the two cells `b` (sorted, sum `523`):
`w = [σ = 1]`, `num = 2 e₂ + σ e₀ - σ e₁`. -/
def ds3RTerm2 (T1 : Nat) (T2 T3 T4 : List Nat) (b : List Nat) : Nat :=
  ds3RTermG nl(2) (@Bool.rec (fun _ => Nat) nl(0) nl(1) (Nat.beq (Nat.sub nl(524) (ds3SumN b)) nl(1)))
    nl(1) (ds3RVal T1 T2 T3 T4 nl(2) b)
    (ds3ProdN b) (ds3ProdN (ds3MapSucc b)) (ds3SymN b)
    (Nat.sub (Nat.add (Nat.mul nl(2) (ds3EsV (ds3MapSucc b)).2.2.1)
        (Nat.mul (Nat.sub nl(524) (ds3SumN b)) (ds3EsV (ds3MapSucc b)).1))
      (Nat.mul (Nat.sub nl(524) (ds3SumN b)) (ds3EsV (ds3MapSucc b)).2.1))

/-- Mirror of `dsBoxesBetween k lo smin smax`, summing `g (pre ++ box)`. -/
def ds3BoxSum (g : List Nat → Nat) (k : Nat) : Nat → Nat → Nat → List Nat → Nat :=
  @Nat.rec (fun _ => Nat → Nat → Nat → List Nat → Nat)
    (fun _ smin _ pre => @Bool.rec (fun _ => Nat) nl(0) (g pre) (Nat.beq smin nl(0)))
    (fun k ih lo smin smax pre =>
      ds3LoopSum (fun b => ih b (Nat.sub smin b) (Nat.sub smax b) (ds3Snoc pre b))
        lo (Nat.add (Nat.div smax (Nat.add k nl(1))) nl(1))) k

/-- Overshoot chunk (five cells): `Σ ds3RTerm5` over the boxes `[b1, b2, …]` with `b2 ∈ [lo, hi)`
(the sum of the cells lies in `[520, 523]`). -/
def ds3RChunk (T1 : Nat) (T2 T3 T4 : List Nat) (b1 lo hi : Nat) : Nat :=
  ds3LoopSum (fun b2 => ds3BoxSum (ds3RTerm5 T1 T2 T3 T4) nl(3) b2 (Nat.sub (Nat.sub nl(520) b1) b2)
      (Nat.sub (Nat.sub nl(523) b1) b2) [b1, b2])
    lo (ds3MinN hi (Nat.add (Nat.div (Nat.sub nl(523) b1) nl(4)) nl(1)))

/-- Overshoot sum over the five-cell boxes with first cell in `[lo, hi)` (`b1 ≤ 104`). -/
def ds3RChunk0 (T1 : Nat) (T2 T3 T4 : List Nat) (lo hi : Nat) : Nat :=
  ds3LoopSum (fun b1 => ds3RChunk T1 T2 T3 T4 b1 b1 nl(524)) lo (ds3MinN hi nl(105))

/-- Overshoot sum of the two-cell boxes (`b1 + b2 = 523`, `b1 ≤ 261`): a single chunk. -/
def ds3RChunk2 (T1 : Nat) (T2 T3 T4 : List Nat) : Nat :=
  ds3BoxSum (ds3RTerm2 T1 T2 T3 T4) nl(2) nl(68) nl(523) nl(523) []

end

end Goldbach.DS3Sign
