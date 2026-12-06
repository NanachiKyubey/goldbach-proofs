/-!
# Double sieve 2 sign certificate: the kernel-facing computations (no imports)

Everything the data shards evaluate with `decide +kernel` lives here, on natural numbers only and
without any import, so a shard needs only this file and the table data. The soundness against the
frozen definitions of `Goldbach/DoubleSieve2Defs.lean` is proved in `DoubleSieve2SignAuxEval.lean`
(evaluator = `ds2Poly`), `DoubleSieve2SignAuxEnum.lean` (the chunk checks cover every `ds2Valid`
list), `DoubleSieve2SignAuxMass.lean`, `DoubleSieve2SignAuxMassTerm.lean` (overshoot terms of `ds2RMassK`) and
`DoubleSieve2Sign.lean` (interfaces and full specification of the certificate shards).

The functions are written with the recursors `Nat.rec`, `List.rec`, `Bool.rec` and the primitive
operations `Nat.add`, `Nat.mul`, `Nat.sub`, `Nat.div`, `Nat.mod`, `Nat.shiftRight`, `Nat.ble`,
`Nat.blt`, `Nat.beq` (all GMP-accelerated in the kernel) on raw literals: no instance unfolding,
no `match` compilation, no `brecOn`.

## Storage format of a table (`T1 : ℕ`, `T2 T3 T4 : List ℕ`)

Words of 39-bit fields, `ds2Dig T i = ⌊T / 2^(39 i)⌋ mod 2^39`. The field of an eligible sorted cell
list `b` (length 1 to 4, cells `≥ 44`, sum `≤ 189`) is `2^38 + 5·10^8 + τ b`, with `x = c - 44`:

* singles `[a]`: field `x_a` of `T1` (146 fields);
* pairs `[a, b]`, `a ≤ b`: field `x_b` of the row `x_a` of `T2` (51 rows of 102 fields);
* triples `[a, b, c]`: field `58 x_b + x_c` of the row `x_a` of `T3` (20 rows of 1682 fields);
* quadruples `[a, b, c, d]`: field `98 x_b + 14 x_c + x_d` of the row `x_a` of `T4` (4 rows of 490 fields).

The neutral field (entry `0`, and every slot that is not eligible) is `2^38 + 5·10^8 = 275377906944`.
`ds2TabWF` checks `2^38 ≤ field ≤ 2^38 + 10^9` on all slots; the table is `ds2TableOf T1 T2 T3 T4`
(clamped, see the Eval file, so `ds2TableOK` holds for every data).

## The evaluator

For a sorted cell list `cells` (all `≥ 44`) of a label list with weighted sum `s` and `nf` prime
factors, `ds2AccN T1 T2 T3 T4 plus s nf cells = 10^8 + Σ (2^38 + 5·10^8 + value)` over the marks of one
to four positions with cell sum `< 190` (sure marks: `value = τ`; absent: `0`; straddle:
`max τ 0` / `min τ 0`). So `ds2Poly = acc mod 2^38 - 5·10^8 ⌊acc / 2^38⌋`.
A mark with `bs + j ≤ 190` is sure for every `s, nf`; only pairs with `bs = 189`, triples with
`bs ∈ {188, 189}` and quadruples with `bs ∈ {187, 188, 189}` need the status test (`ds2Bnd`).
-/

namespace Goldbach.DS2Sign

/- Kernel-only definitions (recursors): no compiled code is needed. -/
noncomputable section

local macro "nl(" n:num ")" : term => `(nat_lit $n)

/-- Field `i` of `T` (39 bits). -/
def ds2Dig (T i : Nat) : Nat := Nat.mod (Nat.shiftRight T (Nat.mul nl(39) i)) nl(549755813888)

/-- Entry `i` of a list (`0` past the end). -/
def ds2Nth (l : List Nat) : Nat → Nat :=
  @List.rec Nat (fun _ => Nat → Nat) (fun _ => nl(0))
    (fun x _ ih i => @Nat.rec (fun _ => Nat) x (fun j _ => ih j) i) l

/-- Field of a single (`T1`), a pair (row of `a`), a triple (row of `a`, `k3 = 58 (b - 44)`),
a quadruple (row of `a`, `k4 = 98 (b - 44) + 14 (c - 44)`). -/
def ds2F1 (T1 a : Nat) : Nat := ds2Dig T1 (Nat.sub a nl(44))
def ds2F2 (R b : Nat) : Nat := ds2Dig R (Nat.sub b nl(44))
def ds2F3 (R k3 c : Nat) : Nat := ds2Dig R (Nat.sub (Nat.add k3 c) nl(44))
def ds2F4 (R k4 d : Nat) : Nat := ds2Dig R (Nat.sub (Nat.add k4 d) nl(44))

/-- A mark with `bs + j ≥ 191` (and `bs ≤ 189`), field `dd`.
Sure iff `336 + bs ≤ 190 + s`; absent iff `190 + nf + s ≤ 336 + bs + j`; else straddle. -/
def ds2Bnd (plus : Bool) (s nf bs j dd acc : Nat) : Nat :=
  @Bool.rec (fun _ => Nat)
    (@Bool.rec (fun _ => Nat)
      (Nat.add acc (@Bool.rec (fun _ => Nat)
          (@Bool.rec (fun _ => Nat) dd nl(275377906944) (Nat.ble dd nl(275377906944)))
          (@Bool.rec (fun _ => Nat) nl(275377906944) dd (Nat.ble dd nl(275377906944)))
          plus))
      (Nat.add acc nl(275377906944))
      (Nat.ble (Nat.add (Nat.add nl(190) nf) s) (Nat.add (Nat.add nl(336) bs) j)))
    (Nat.add acc dd)
    (Nat.ble (Nat.add nl(336) bs) (Nat.add nl(190) s))

/-- Quadruples `(a, b, c, d)`, `d` over `l`; `R` is the row of `a`, `k4 = 98 (b - 44) + 14 (c - 44)`,
`bs = a + b + c`. Sure iff `bs + d ≤ 186`. -/
def ds2Go4 (R : Nat) (plus : Bool) (s nf k4 bs : Nat) (l : List Nat) : Nat → Nat :=
  @List.rec Nat (fun _ => Nat → Nat) (fun acc => acc)
    (fun d _ ih acc =>
      @Bool.rec (fun _ => Nat)
        (@Bool.rec (fun _ => Nat) acc
          (ih (ds2Bnd plus s nf (Nat.add bs d) nl(4) (ds2F4 R k4 d) acc))
          (Nat.blt (Nat.add bs d) nl(190)))
        (ih (Nat.add acc (ds2F4 R k4 d)))
        (Nat.ble (Nat.add bs d) nl(186))) l

/-- Triples `(a, b, c)`, `c` over `l`, each followed by its quadruples; `R3`, `R4` are the rows of
`a`, `k3 = 58 (b - 44)`, `k4b = 98 (b - 44)`, `bs = a + b`. Sure iff `bs + c ≤ 187`. -/
def ds2Go3 (R3 R4 : Nat) (plus : Bool) (s nf k3 k4b bs : Nat) (l : List Nat) : Nat → Nat :=
  @List.rec Nat (fun _ => Nat → Nat) (fun acc => acc)
    (fun c l' ih acc =>
      @Bool.rec (fun _ => Nat)
        (@Bool.rec (fun _ => Nat) acc
          (ih (ds2Bnd plus s nf (Nat.add bs c) nl(3) (ds2F3 R3 k3 c) acc))
          (Nat.blt (Nat.add bs c) nl(190)))
        (ih (ds2Go4 R4 plus s nf (Nat.add k4b (Nat.mul nl(14) (Nat.sub c nl(44)))) (Nat.add bs c) l'
          (Nat.add acc (ds2F3 R3 k3 c))))
        (Nat.ble (Nat.add bs c) nl(187))) l

/-- Pairs `(a, b)`, `b` over `l`, each followed by its triples; `R2` is the row of `a`.
Sure iff `a + b ≤ 188`. -/
def ds2Go2 (R2 : Nat) (T3 T4 : List Nat) (plus : Bool) (s nf a : Nat) (l : List Nat) : Nat → Nat :=
  @List.rec Nat (fun _ => Nat → Nat) (fun acc => acc)
    (fun b l' ih acc =>
      @Bool.rec (fun _ => Nat)
        (@Bool.rec (fun _ => Nat) acc
          (ih (ds2Bnd plus s nf (Nat.add a b) nl(2) (ds2F2 R2 b) acc))
          (Nat.blt (Nat.add a b) nl(190)))
        (ih (ds2Go3 (ds2Nth T3 (Nat.sub a nl(44))) (ds2Nth T4 (Nat.sub a nl(44))) plus s nf
          (Nat.mul nl(58) (Nat.sub b nl(44))) (Nat.mul nl(98) (Nat.sub b nl(44))) (Nat.add a b) l'
          (Nat.add acc (ds2F2 R2 b))))
        (Nat.ble (Nat.add a b) nl(188))) l

/-- Singles `a` over `l`, each followed by its pairs. -/
def ds2Go1 (T1 : Nat) (T2 T3 T4 : List Nat) (plus : Bool) (s nf : Nat) (l : List Nat) : Nat → Nat :=
  @List.rec Nat (fun _ => Nat → Nat) (fun acc => acc)
    (fun a l' ih acc =>
      @Bool.rec (fun _ => Nat) acc
        (ih (ds2Go2 (ds2Nth T2 (Nat.sub a nl(44))) T3 T4 plus s nf a l' (Nat.add acc (ds2F1 T1 a))))
        (Nat.blt a nl(190))) l

/-- The accumulator of a list: `10^8 + Σ` fields of the marks. -/
def ds2AccN (T1 : Nat) (T2 T3 T4 : List Nat) (plus : Bool) (s nf : Nat) (cells : List Nat) : Nat :=
  ds2Go1 T1 T2 T3 T4 plus s nf cells nl(100000000)

/-- The test of one list with weighted sum `s`, `nf` prime factors and `len` entries:
majorant `5·10^8 K ≤ P`, minorant `P ≤ 5·10^8 K` unless `nf = len ∈ {2, 5}` (squarefree, two or five
primes), where `acc = P + 2^38 K`. -/
def ds2TestN (T1 : Nat) (T2 T3 T4 : List Nat) (plus : Bool) (s nf len : Nat) (cells : List Nat) : Bool :=
  @Bool.rec (fun _ => Bool)
    (@Bool.rec (fun _ => Bool)
      (Nat.ble (Nat.mod (ds2AccN T1 T2 T3 T4 false s nf cells) nl(274877906944))
        (Nat.mul nl(500000000) (Nat.shiftRight (ds2AccN T1 T2 T3 T4 false s nf cells) nl(38))))
      true
      (@Bool.rec (fun _ => Bool) false
        (@Bool.rec (fun _ => Bool) (Nat.beq len nl(5)) true (Nat.beq len nl(2))) (Nat.beq nf len)))
    (Nat.ble (Nat.mul nl(500000000) (Nat.shiftRight (ds2AccN T1 T2 T3 T4 true s nf cells) nl(38)))
      (Nat.mod (ds2AccN T1 T2 T3 T4 true s nf cells) nl(274877906944)))
    plus

/-! ## Loops and the enumerator -/

/-- `f k` for all `lo ≤ k < hi` (descending from `hi - 1`; the loop variable is a literal). -/
def ds2Loop (f : Nat → Bool) (lo hi : Nat) : Bool :=
  @Nat.rec (fun _ => Bool) true
    (fun k ih => @Bool.rec (fun _ => Bool) (@Bool.rec (fun _ => Bool) false ih (f k)) true (Nat.blt k lo)) hi

/-- `Σ f k` over `lo ≤ k < hi`. -/
def ds2LoopSum (f : Nat → Nat) (lo hi : Nat) : Nat :=
  @Nat.rec (fun _ => Nat) nl(0)
    (fun k ih => @Bool.rec (fun _ => Nat) (Nat.add (f k) ih) nl(0) (Nat.blt k lo)) hi

/-- Append one cell. -/
def ds2Snoc (l : List Nat) (c : Nat) : List Nat :=
  @List.rec Nat (fun _ => List Nat) [c] (fun x _ ih => x :: ih) l

def ds2MinN (a b : Nat) : Nat := @Bool.rec (fun _ => Nat) b a (Nat.ble a b)
def ds2MaxN (a b : Nat) : Nat := @Bool.rec (fun _ => Nat) a b (Nat.ble a b)

/-- The prefix is a valid list (`2 ≤ len`, `336 < s + nf`) and passes the test. -/
def ds2Leaf (T1 : Nat) (T2 T3 T4 : List Nat) (plus : Bool) (s nf len : Nat) (cells : List Nat) : Bool :=
  @Bool.rec (fun _ => Bool) true (ds2TestN T1 T2 T3 T4 plus s nf len cells)
    (@Bool.rec (fun _ => Bool) false (Nat.blt nl(336) (Nat.add s nf)) (Nat.ble nl(2) len))

/-- Lowest cell of a next label with multiplicity `m` (`m ≥ 2` needs `c ≥ 95`). -/
def ds2LoM (lo m : Nat) : Nat := @Bool.rec (fun _ => Nat) (ds2MaxN lo nl(95)) lo (Nat.beq m nl(1))

/-- End of the cells after which another label fits: `c (m + 1) ≤ 335 - s`, `nf + m < 7`. -/
def ds2ExtHi (s nf m : Nat) : Nat :=
  @Bool.rec (fun _ => Nat) nl(0) (Nat.add (Nat.div (Nat.sub nl(335) s) (Nat.add m nl(1))) nl(1))
    (Nat.blt (Nat.add nf m) nl(7))

/-- Start of the cells that close a valid list: `c m ≥ 337 - nf - m - s` (and not below the
extendable range). -/
def ds2FinLo (lo s nf m : Nat) : Nat :=
  ds2MaxN (ds2MaxN (ds2LoM lo m) (ds2ExtHi s nf m))
    (Nat.div (Nat.sub (Nat.add (Nat.sub (Nat.sub (Nat.sub nl(337) nf) m) s) m) nl(1)) m)

/-- Children with multiplicity `m` and cell in `[clo, chi)`: cells in `[ds2LoM, ds2ExtHi)` and in
`[ds2FinLo, (335 - s)/m + 1)`. -/
def ds2Kids (ih : Nat → Nat → Nat → Nat → List Nat → Bool) (lo s nf len : Nat) (cells : List Nat)
    (clo chi m : Nat) : Bool :=
  @Bool.rec (fun _ => Bool) false
    (ds2Loop (fun c => ih c (Nat.add s (Nat.mul c m)) (Nat.add nf m) (Nat.add len nl(1)) (ds2Snoc cells c))
      (ds2MaxN (ds2FinLo lo s nf m) clo) (ds2MinN (Nat.add (Nat.div (Nat.sub nl(335) s) m) nl(1)) chi))
    (ds2Loop (fun c => ih c (Nat.add s (Nat.mul c m)) (Nat.add nf m) (Nat.add len nl(1)) (ds2Snoc cells c))
      (ds2MaxN (ds2LoM lo m) clo) (ds2MinN (ds2ExtHi s nf m) chi))

/-- Multiplicities `1 ≤ m < min (8 - nf) ((335 - s)/lo + 1)`. -/
def ds2MHi (lo s nf : Nat) : Nat := ds2MinN (Nat.sub nl(8) nf) (Nat.add (Nat.div (Nat.sub nl(335) s) lo) nl(1))

/-- All valid lists extending a prefix (cells `cells`, last cell `lo`, weighted sum `s`, `nf` prime
factors, `len` entries) by at most `fuel` labels pass the test. -/
def ds2Walk (T1 : Nat) (T2 T3 T4 : List Nat) (plus : Bool) (fuel : Nat) :
    Nat → Nat → Nat → Nat → List Nat → Bool :=
  @Nat.rec (fun _ => Nat → Nat → Nat → Nat → List Nat → Bool)
    (fun _ s nf len cells => ds2Leaf T1 T2 T3 T4 plus s nf len cells)
    (fun _ ih lo s nf len cells =>
      @Bool.rec (fun _ => Bool) false
        (ds2Loop (ds2Kids ih lo s nf len cells nl(0) nl(336)) nl(1) (ds2MHi lo s nf))
        (ds2Leaf T1 T2 T3 T4 plus s nf len cells)) fuel

/-- Multiplicities `m < ds2MTop c` are allowed for the cell `c` (`m ≥ 2` needs `c ≥ 95`). -/
def ds2MTop (c : Nat) : Nat := @Bool.rec (fun _ => Nat) nl(2) nl(8) (Nat.blt nl(94) c)

/-! ## Chunk checks (the statements of the data shards)

`ds2Chunk T1 T2 T3 T4 plus c1 c2 lo hi`: every valid list whose first two cells are `c1 ≤ c2` and whose
third cell lies in `[lo, hi)` passes; if `lo ≤ c2`, so do the lists of length two with cells
`c1, c2`. `ds2Chunk1 … c1 lo hi`: every valid list with first cell `c1` and second cell in `[lo, hi)`.
`ds2Chunk0 … lo hi`: every valid list with first cell in `[lo, hi)`. Join lemmas in
`DoubleSieve2SignAuxEnum.lean`; `ds2Chunk0 T1 T2 T3 T4 plus 44 336 = true` gives the sign certificate. -/

/-- The prefix `[(c1, m1), (c2, m2)]`: its own test if `lo ≤ c2`, and its children with third cell
in `[lo, hi)`. -/
def ds2Pre2 (T1 : Nat) (T2 T3 T4 : List Nat) (plus : Bool) (c1 c2 lo hi s nf : Nat) : Bool :=
  @Bool.rec (fun _ => Bool) false
    (ds2Loop (ds2Kids (ds2Walk T1 T2 T3 T4 plus nl(4)) c2 s nf nl(2) [c1, c2] lo hi) nl(1) (ds2MHi c2 s nf))
    (@Bool.rec (fun _ => Bool) true (ds2Leaf T1 T2 T3 T4 plus s nf nl(2) [c1, c2]) (Nat.ble lo c2))

def ds2Chunk (T1 : Nat) (T2 T3 T4 : List Nat) (plus : Bool) (c1 c2 lo hi : Nat) : Bool :=
  ds2Loop (fun m1 =>
    ds2Loop (fun m2 =>
      @Bool.rec (fun _ => Bool) true
        (ds2Pre2 T1 T2 T3 T4 plus c1 c2 lo hi (Nat.add (Nat.mul c1 m1) (Nat.mul c2 m2)) (Nat.add m1 m2))
        (Nat.blt (Nat.add (Nat.mul c1 m1) (Nat.mul c2 m2)) nl(336)))
      nl(1) (ds2MinN (Nat.sub nl(8) m1) (ds2MTop c2)))
    nl(1) (ds2MTop c1)

def ds2Chunk1 (T1 : Nat) (T2 T3 T4 : List Nat) (plus : Bool) (c1 lo hi : Nat) : Bool :=
  ds2Loop (fun c2 => ds2Chunk T1 T2 T3 T4 plus c1 c2 c2 nl(336)) lo (ds2MinN hi (Nat.sub nl(336) c1))

def ds2Chunk0 (T1 : Nat) (T2 T3 T4 : List Nat) (plus : Bool) (lo hi : Nat) : Bool :=
  ds2Loop (fun c1 => ds2Chunk1 T1 T2 T3 T4 plus c1 c1 nl(336)) lo (ds2MinN hi nl(168))

/-! ## Well-formed tables -/

/-- `2^38 ≤ field ≤ 2^38 + 10^9` for the fields `0, …, n - 1` of `T`. -/
def ds2WordWF (T n : Nat) : Bool :=
  ds2Loop (fun i => @Bool.rec (fun _ => Bool) false (Nat.ble (ds2Dig T i) nl(275877906944))
    (Nat.ble nl(274877906944) (ds2Dig T i))) nl(0) n

/-- All fields read by the evaluator are well formed. -/
def ds2TabWF (T1 : Nat) (T2 T3 T4 : List Nat) : Bool :=
  @Bool.rec (fun _ => Bool) false
    (@Bool.rec (fun _ => Bool) false
      (@Bool.rec (fun _ => Bool) false
        (ds2Loop (fun r => ds2WordWF (ds2Nth T4 r) nl(490)) nl(0) nl(4))
        (ds2Loop (fun r => ds2WordWF (ds2Nth T3 r) nl(1682)) nl(0) nl(20)))
      (ds2Loop (fun r => ds2WordWF (ds2Nth T2 r) nl(102)) nl(0) nl(51)))
    (ds2WordWF T1 nl(146))

/-! ## Overshoot terms of `ds2RMassK` (per-list ceilings at scale `10^30`) -/

/-- `count x l`. -/
def ds2Cnt (x : Nat) (l : List Nat) : Nat :=
  @List.rec Nat (fun _ => Nat) nl(0)
    (fun y _ ih => @Bool.rec (fun _ => Nat) ih (Nat.add ih nl(1)) (Nat.beq y x)) l

/-- `dsSym` (product of the factorials of the multiplicities), via `dsSym (x :: l) = (count x l + 1) dsSym l`. -/
def ds2SymN (l : List Nat) : Nat :=
  @List.rec Nat (fun _ => Nat) nl(1) (fun x l' ih => Nat.mul (Nat.add (ds2Cnt x l') nl(1)) ih) l

def ds2ProdN (l : List Nat) : Nat :=
  @List.rec Nat (fun _ => Nat) nl(1) (fun x _ ih => Nat.mul x ih) l

def ds2SumN (l : List Nat) : Nat :=
  @List.rec Nat (fun _ => Nat) nl(0) (fun x _ ih => Nat.add x ih) l

/-- `l.map (· + 1)`. -/
def ds2MapSucc (l : List Nat) : List Nat :=
  @List.rec Nat (fun _ => List Nat) [] (fun x _ ih => Nat.add x nl(1) :: ih) l

/-- `(e₀, …, e₅)` of a list (elementary symmetric polynomials), as `ds2Esym`. -/
def ds2EsV (c : List Nat) : Nat × Nat × Nat × Nat × Nat × Nat :=
  @List.rec Nat (fun _ => Nat × Nat × Nat × Nat × Nat × Nat) (nl(1), nl(0), nl(0), nl(0), nl(0), nl(0))
    (fun a _ ih => (nl(1), Nat.add ih.2.1 (Nat.mul a ih.1), Nat.add ih.2.2.1 (Nat.mul a ih.2.1),
      Nat.add ih.2.2.2.1 (Nat.mul a ih.2.2.1), Nat.add ih.2.2.2.2.1 (Nat.mul a ih.2.2.2.1),
      Nat.add ih.2.2.2.2.2 (Nat.mul a ih.2.2.2.2.1))) c

/-- `24 · dsIH5 σ`. -/
def ds2IHN (σ : Nat) : Nat :=
  @Bool.rec (fun _ => Nat)
    (@Bool.rec (fun _ => Nat) nl(0) nl(11) (@Bool.rec (fun _ => Bool) (Nat.beq σ nl(3)) true (Nat.beq σ nl(2))))
    nl(1) (@Bool.rec (fun _ => Bool) (Nat.beq σ nl(4)) true (Nat.beq σ nl(1)))

/-- `⌈x / D⌉`. -/
def ds2CeilDiv (x D : Nat) : Nat := Nat.div (Nat.sub (Nat.add x D) nl(1)) D

/-- `max (ds2Poly τ false (b.map (·, 1))) 0` for the `k` cells `b` (sorted): from the accumulator. -/
def ds2RVal (T1 : Nat) (T2 T3 T4 : List Nat) (k : Nat) (b : List Nat) : Nat :=
  Nat.sub (Nat.mod (ds2AccN T1 T2 T3 T4 false (ds2SumN b) k b) nl(274877906944))
    (Nat.mul nl(500000000) (Nat.shiftRight (ds2AccN T1 T2 T3 T4 false (ds2SumN b) k b) nl(38)))

/-- `⌈10^22 · 336 · r · w · num / (wd · k · pb · pc · sy)⌉`, the ceiling at scale `10^30` of
`r/10^8 · 336 · (w/wd) · (num/k) / (pb · pc · sy)`. -/
def ds2RTermG (k w wd r pb pc sy num : Nat) : Nat :=
  ds2CeilDiv (Nat.mul (Nat.mul nl(336) (Nat.pow nl(10) nl(22))) (Nat.mul r (Nat.mul w num)))
    (Nat.mul wd (Nat.mul k (Nat.mul pb (Nat.mul pc sy))))

/-- Ceiling of the term of `ds2RMassK τ 5` at the five cells `b` (sorted, sum in `[332, 335]`):
`w = 24 · IH₅ (336 - Σ b)`, `num = 5 e₅ + σ e₃ - σ e₄` with `σ = 336 - Σ b` and `e_j = e_j (b + 1)`. -/
def ds2RTerm5 (T1 : Nat) (T2 T3 T4 : List Nat) (b : List Nat) : Nat :=
  ds2RTermG nl(5) (ds2IHN (Nat.sub nl(336) (ds2SumN b))) nl(24) (ds2RVal T1 T2 T3 T4 nl(5) b)
    (ds2ProdN b) (ds2ProdN (ds2MapSucc b)) (ds2SymN b)
    (Nat.sub (Nat.add (Nat.mul nl(5) (ds2EsV (ds2MapSucc b)).2.2.2.2.2)
        (Nat.mul (Nat.sub nl(336) (ds2SumN b)) (ds2EsV (ds2MapSucc b)).2.2.2.1))
      (Nat.mul (Nat.sub nl(336) (ds2SumN b)) (ds2EsV (ds2MapSucc b)).2.2.2.2.1))

/-- Ceiling of the term of `ds2RMassK τ 2` at the two cells `b` (sorted, sum `335`):
`w = [σ = 1]`, `num = 2 e₂ + σ e₀ - σ e₁`. -/
def ds2RTerm2 (T1 : Nat) (T2 T3 T4 : List Nat) (b : List Nat) : Nat :=
  ds2RTermG nl(2) (@Bool.rec (fun _ => Nat) nl(0) nl(1) (Nat.beq (Nat.sub nl(336) (ds2SumN b)) nl(1)))
    nl(1) (ds2RVal T1 T2 T3 T4 nl(2) b)
    (ds2ProdN b) (ds2ProdN (ds2MapSucc b)) (ds2SymN b)
    (Nat.sub (Nat.add (Nat.mul nl(2) (ds2EsV (ds2MapSucc b)).2.2.1)
        (Nat.mul (Nat.sub nl(336) (ds2SumN b)) (ds2EsV (ds2MapSucc b)).1))
      (Nat.mul (Nat.sub nl(336) (ds2SumN b)) (ds2EsV (ds2MapSucc b)).2.1))

/-- Mirror of `dsBoxesBetween k lo smin smax`, summing `g (pre ++ box)`. -/
def ds2BoxSum (g : List Nat → Nat) (k : Nat) : Nat → Nat → Nat → List Nat → Nat :=
  @Nat.rec (fun _ => Nat → Nat → Nat → List Nat → Nat)
    (fun _ smin _ pre => @Bool.rec (fun _ => Nat) nl(0) (g pre) (Nat.beq smin nl(0)))
    (fun k ih lo smin smax pre =>
      ds2LoopSum (fun b => ih b (Nat.sub smin b) (Nat.sub smax b) (ds2Snoc pre b))
        lo (Nat.add (Nat.div smax (Nat.add k nl(1))) nl(1))) k

/-- Overshoot chunk (five cells): `Σ ds2RTerm5` over the boxes `[b1, b2, …]` with `b2 ∈ [lo, hi)`
(the sum of the cells lies in `[332, 335]`). -/
def ds2RChunk (T1 : Nat) (T2 T3 T4 : List Nat) (b1 lo hi : Nat) : Nat :=
  ds2LoopSum (fun b2 => ds2BoxSum (ds2RTerm5 T1 T2 T3 T4) nl(3) b2 (Nat.sub (Nat.sub nl(332) b1) b2)
      (Nat.sub (Nat.sub nl(335) b1) b2) [b1, b2])
    lo (ds2MinN hi (Nat.add (Nat.div (Nat.sub nl(335) b1) nl(4)) nl(1)))

/-- Overshoot sum over the five-cell boxes with first cell in `[lo, hi)` (`b1 ≤ 67`). -/
def ds2RChunk0 (T1 : Nat) (T2 T3 T4 : List Nat) (lo hi : Nat) : Nat :=
  ds2LoopSum (fun b1 => ds2RChunk T1 T2 T3 T4 b1 b1 nl(336)) lo (ds2MinN hi nl(68))

/-- Overshoot sum of the two-cell boxes (`b1 + b2 = 335`, `b1 ≤ 167`): a single chunk. -/
def ds2RChunk2 (T1 : Nat) (T2 T3 T4 : List Nat) : Nat :=
  ds2BoxSum (ds2RTerm2 T1 T2 T3 T4) nl(2) nl(44) nl(335) nl(335) []

end

end Goldbach.DS2Sign
