import Goldbach.DoubleSieve4SignAuxCompute

/-!
# Double sieve 4 mean certificate: the kernel-facing computations (module D2-data)

Natural numbers only, no Mathlib import (only the import-free S2-core file
`Goldbach/DoubleSieve4SignAuxCompute.lean`, for `ds4Nth`, `ds4F1 … ds4F4`, `ds4SumN`, `ds4ProdN`, `ds4SymN`,
`ds4LoopSum`, `ds4BoxSum`, `ds4Loop`). The data shards `Goldbach/DoubleSieve4MeanDataShard*.lean` evaluate these
functions with `decide +kernel`; the soundness against the frozen `ds4Uncut`, `ds4Cut`, `ds4Sub`,
`ds4BoxBounds`, `ds4BoxTerm`, `ds4MeanLB`, `ds4GridOK` of `Goldbach/DoubleSieve4Defs.lean` is proved in
`Goldbach/DoubleSieve4MeanDataSound*.lean`.

* `DQ`: an exact rational `(p - n)/d` with natural `p n d` (denominators are not reduced; the value is
  read in `ℚ`, so `d = 0` means `0`). All operations are exact (`qadd`, `qneg`, `qsub`, `qmul`, `qinv`,
  `qabs`); `qadd` returns the normalized form `(p - n, n - p)` (truncated subtractions).
* The density grid is `G : List (List Nat)`: rows of words of 256 lanes of 82 bits; `gridF G i` is lane
  `t % 256` of word `(t / 256) % 16` of row `t / 4096`, `t = i - 10624`.
* `uncutQ G S ms`, `cutQ G S ms m`, `subQ G b js`: the bounds `(lo, hi)` of `ds4Uncut`, `ds4Cut`, `ds4Sub`
  as exact rationals.
* `boxLB neg G T1 T2 T3 T4 b = (P, N)`: `P - N = ⌊10^30 · ds4BoxTerm τ (gridF G) b⌋` summed over the
  sub-boxes of a cut box (`τ = ds4TableOf T1 T2 T3 T4`, negated when `neg`).
-/

namespace Goldbach.DS4Mean

open Goldbach.DS4Sign

noncomputable section

local macro "nl(" n:num ")" : term => `(nat_lit $n)

/-! ## Exact rationals over the naturals -/

/-- The rational `(p - n) / d`. -/
structure DQ where
  p : Nat
  n : Nat
  d : Nat

/-- Normalized `(p - n) / d`. -/
def qmk (p n d : Nat) : DQ := DQ.mk (Nat.sub p n) (Nat.sub n p) d

/-- Sum (a zero denominator stands for the value `0`). -/
def qadd (a b : DQ) : DQ :=
  @Bool.rec (fun _ => DQ)
    (@Bool.rec (fun _ => DQ)
      (qmk (Nat.add (Nat.mul a.p b.d) (Nat.mul b.p a.d)) (Nat.add (Nat.mul a.n b.d) (Nat.mul b.n a.d))
        (Nat.mul a.d b.d))
      a (Nat.beq b.d nl(0)))
    b (Nat.beq a.d nl(0))

def qneg (a : DQ) : DQ := DQ.mk a.n a.p a.d

def qsub (a b : DQ) : DQ := qadd a (qneg b)

def qmul (a b : DQ) : DQ :=
  DQ.mk (Nat.add (Nat.mul a.p b.p) (Nat.mul a.n b.n)) (Nat.add (Nat.mul a.p b.n) (Nat.mul a.n b.p))
    (Nat.mul a.d b.d)

/-- Inverse (`0⁻¹ = 0`). -/
def qinv (a : DQ) : DQ :=
  @Bool.rec (fun _ => DQ) (DQ.mk nl(0) a.d (Nat.sub a.n a.p)) (DQ.mk a.d nl(0) (Nat.sub a.p a.n))
    (Nat.ble a.n a.p)

def qdiv (a b : DQ) : DQ := qmul a (qinv b)

def qabs (a : DQ) : DQ := DQ.mk (Nat.add (Nat.sub a.p a.n) (Nat.sub a.n a.p)) nl(0) a.d

/-- `(⌊D x⌋⁺, ⌊D x⌋⁻)`: the positive and negative parts of `⌊D x⌋`. -/
def qfloor (D : Nat) (a : DQ) : Nat × Nat :=
  (Nat.div (Nat.mul (Nat.sub a.p a.n) D) a.d,
    Nat.div (Nat.sub (Nat.add (Nat.mul (Nat.sub a.n a.p) D) a.d) nl(1)) a.d)

/-- `Π g x` over a list. -/
def qprodMap (g : Nat → DQ) (l : List Nat) : DQ :=
  @List.rec Nat (fun _ => DQ) (DQ.mk nl(1) nl(0) nl(1)) (fun x _ ih => qmul (g x) ih) l

/-- `Σ g x` over a list. -/
def qsumMap (g : Nat → DQ) (l : List Nat) : DQ :=
  @List.rec Nat (fun _ => DQ) (DQ.mk nl(0) nl(0) nl(1)) (fun x _ ih => qadd (g x) ih) l

/-- `ds4GridErr = 10⁻⁶`. -/
def qerr : DQ := DQ.mk nl(1) nl(0) nl(1000000)

/-! ## The grid -/

/-- `2^82`. -/
def ds4Lane : Nat := nl(4835703278458516698824704)

/-- Entry `i` of a list of lists (`[]` past the end). -/
def ds4Nth2 (l : List (List Nat)) : Nat → List Nat :=
  @List.rec (List Nat) (fun _ => Nat → List Nat) (fun _ => [])
    (fun x _ ih i => @Nat.rec (fun _ => List Nat) x (fun j _ => ih j) i) l

/-- The grid value `f i` (`i ≥ 10624`; smaller `i` read the lane of `10624`). -/
def gridF (G : List (List Nat)) (i : Nat) : Nat :=
  Nat.mod
    (Nat.shiftRight
      (ds4Nth (ds4Nth2 G (Nat.div (Nat.sub i nl(10624)) nl(4096)))
        (Nat.mod (Nat.div (Nat.sub i nl(10624)) nl(256)) nl(16)))
      (Nat.mul nl(82) (Nat.mod (Nat.sub i nl(10624)) nl(256))))
    ds4Lane

/-- `ds4Gv f i = 82048 f(i) / (10^24 i)`. -/
def qgv (G : List (List Nat)) (i : Nat) : DQ :=
  DQ.mk (Nat.mul nl(82048) (gridF G i)) nl(0) (Nat.mul nl(1000000000000000000000000) i)

/-! ## Lemma M1 and Lemma M2 -/

/-- `ds4LogLo m = (6 w² + 2) / (3 w³)`, `w = 2m + 1`. -/
def qlogLo (m : Nat) : DQ :=
  DQ.mk (Nat.add (Nat.mul nl(6) (Nat.mul (Nat.add (Nat.mul nl(2) m) nl(1)) (Nat.add (Nat.mul nl(2) m) nl(1))))
      nl(2)) nl(0)
    (Nat.mul nl(3) (Nat.mul (Nat.add (Nat.mul nl(2) m) nl(1))
      (Nat.mul (Nat.add (Nat.mul nl(2) m) nl(1)) (Nat.add (Nat.mul nl(2) m) nl(1)))))

/-- `w² - 1 = 4 m (m + 1)`. -/
def ds4W2 (m : Nat) : Nat := Nat.mul nl(4) (Nat.mul m (Nat.add m nl(1)))

/-- `ds4LogHi m = (30 w² (w² - 1) + 10 (w² - 1) + 6) / (15 w³ (w² - 1))` (`m ≥ 1`). -/
def qlogHi (m : Nat) : DQ :=
  DQ.mk
    (Nat.add (Nat.add (Nat.mul nl(30) (Nat.mul (Nat.add (ds4W2 m) nl(1)) (ds4W2 m)))
      (Nat.mul nl(10) (ds4W2 m))) nl(6)) nl(0)
    (Nat.mul nl(15) (Nat.mul (Nat.mul (Nat.add (Nat.mul nl(2) m) nl(1)) (Nat.add (ds4W2 m) nl(1))) (ds4W2 m)))

/-- `ds4XHi m = (5 (w² - 1) + 3) / (15 w² (w² - 1))` (`m ≥ 1`). -/
def qxHi (m : Nat) : DQ :=
  DQ.mk (Nat.add (Nat.mul nl(5) (ds4W2 m)) nl(3)) nl(0)
    (Nat.mul nl(15) (Nat.mul (Nat.add (ds4W2 m) nl(1)) (ds4W2 m)))

/-- Length of a list. -/
def ds4LenN (l : List Nat) : Nat := @List.rec Nat (fun _ => Nat) nl(0) (fun _ _ ih => Nat.add ih nl(1)) l

/-- `ds4Node S ms = (2S - 2 Σ ms - k) · (82048 / (2S))`. -/
def nodeN (S : Nat) (ms : List Nat) : Nat :=
  Nat.mul (Nat.sub (Nat.sub (Nat.mul nl(2) S) (Nat.mul nl(2) (ds4SumN ms))) (ds4LenN ms))
    (Nat.div nl(82048) (Nat.mul nl(2) S))

/-- `fp` of `ds4Uncut`: `|f'| ≤ |Gv(i - 10624) - Gv(i)| · 82048/i + 2 · 10⁻⁶ · 82048/i`. -/
def uncFp (G : List (List Nat)) (i : Nat) : DQ :=
  qadd (qmul (qabs (qsub (qgv G (Nat.sub i nl(10624))) (qgv G i))) (DQ.mk nl(82048) nl(0) i))
    (DQ.mk nl(164096) nl(0) (Nat.mul nl(1000000) i))

/-- `sx` of `ds4Uncut`: `Π LogHi · Σ XHi / (S · LogHi)`. -/
def uncSx (S : Nat) (ms : List Nat) : DQ :=
  qmul (qprodMap qlogHi ms) (qsumMap (fun m => qdiv (qxHi m) (qmul (DQ.mk S nl(0) nl(1)) (qlogHi m))) ms)

/-- `rem` of `ds4Uncut`: `150 k / (24 S² Π ms)`. -/
def uncRem (S : Nat) (ms : List Nat) : DQ :=
  DQ.mk (Nat.mul nl(150) (ds4LenN ms)) nl(0) (Nat.mul (Nat.mul nl(24) (Nat.mul S S)) (ds4ProdN ms))

/-- Lemma M1 for the box `∏ [m_i/S, (m_i+1)/S]`: `(lo, hi)` of `ds4Uncut`. -/
def uncutQ (G : List (List Nat)) (S : Nat) (ms : List Nat) : DQ × DQ :=
  (qsub (qsub (qmul (qsub (qgv G (nodeN S ms)) qerr) (qprodMap qlogLo ms))
      (qmul (uncFp G (nodeN S ms)) (uncSx S ms))) (uncRem S ms),
    qadd (qadd (qmul (qadd (qgv G (nodeN S ms)) qerr) (qprodMap qlogHi ms))
      (qmul (uncFp G (nodeN S ms)) (uncSx S ms))) (uncRem S ms))

/-- `ds4VolC k m` for the cut sub-boxes (`1 ≤ m < k ≤ 4`). -/
def volCN (k m : Nat) : DQ :=
  @Bool.rec (fun _ => DQ)
    (@Bool.rec (fun _ => DQ)
      (@Bool.rec (fun _ => DQ) (DQ.mk nl(23) nl(0) nl(24))
        (@Bool.rec (fun _ => DQ) (DQ.mk nl(1) nl(0) nl(2)) (DQ.mk nl(1) nl(0) nl(24)) (Nat.beq m nl(1)))
        (Nat.ble m nl(2)))
      (@Bool.rec (fun _ => DQ) (DQ.mk nl(5) nl(0) nl(6)) (DQ.mk nl(1) nl(0) nl(6)) (Nat.beq m nl(1)))
      (Nat.beq k nl(3)))
    (DQ.mk nl(1) nl(0) nl(2)) (Nat.beq k nl(2))

/-- `ds4MomC k m` for the cut sub-boxes (`1 ≤ m < k ≤ 4`). -/
def momCN (k m : Nat) : DQ :=
  @Bool.rec (fun _ => DQ)
    (@Bool.rec (fun _ => DQ)
      (@Bool.rec (fun _ => DQ) (DQ.mk nl(28) nl(0) nl(15))
        (@Bool.rec (fun _ => DQ) (DQ.mk nl(23) nl(0) nl(30)) (DQ.mk nl(1) nl(0) nl(30)) (Nat.beq m nl(1)))
        (Nat.ble m nl(2)))
      (@Bool.rec (fun _ => DQ) (DQ.mk nl(9) nl(0) nl(8)) (DQ.mk nl(1) nl(0) nl(8)) (Nat.beq m nl(1)))
      (Nat.beq k nl(3)))
    (DQ.mk nl(1) nl(0) nl(3)) (Nat.beq k nl(2))

/-- `vol = V / S^k` of `ds4Cut`. -/
def cutVol (S k m : Nat) : DQ := qmul (volCN k m) (DQ.mk nl(1) nl(0) (Nat.pow S k))

/-- `mom = (M / k - V / 2) / S^(k+1)` of `ds4Cut`. -/
def cutMom (S k m : Nat) : DQ :=
  qmul (qsub (qmul (momCN k m) (DQ.mk nl(1) nl(0) k)) (qmul (volCN k m) (DQ.mk nl(1) nl(0) nl(2))))
    (DQ.mk nl(1) nl(0) (Nat.pow S (Nat.add k nl(1))))

/-- `P = Π 2S/(2a+1)` of `ds4Cut`. -/
def cutP (S : Nat) (ms : List Nat) : DQ :=
  qprodMap (fun a => DQ.mk (Nat.mul nl(2) S) nl(0) (Nat.add (Nat.mul nl(2) a) nl(1))) ms

/-- `sc = Σ 2S/(2a+1)` of `ds4Cut`. -/
def cutSc (S : Nat) (ms : List Nat) : DQ :=
  qsumMap (fun a => DQ.mk (Nat.mul nl(2) S) nl(0) (Nat.add (Nat.mul nl(2) a) nl(1))) ms

/-- `fps = (Gv(i - 10624) - Gv(i)) · 82048 / i` of `ds4Cut`. -/
def cutFps (G : List (List Nat)) (i : Nat) : DQ :=
  qmul (qsub (qgv G (Nat.sub i nl(10624))) (qgv G i)) (DQ.mk nl(82048) nl(0) i)

/-- `efp = 2 · 10⁻⁶ · 82048 / i` of `ds4Cut`. -/
def cutEfp (i : Nat) : DQ := DQ.mk nl(164096) nl(0) (Nat.mul nl(1000000) i)

/-- `pmax = Π S/a`, `sa = Σ S/a`, `sa2 = Σ (S/a)²` of `ds4Cut`. -/
def cutPmax (S : Nat) (ms : List Nat) : DQ := qprodMap (fun a => DQ.mk S nl(0) a) ms
def cutSa (S : Nat) (ms : List Nat) : DQ := qsumMap (fun a => DQ.mk S nl(0) a) ms
def cutSa2 (S : Nat) (ms : List Nat) : DQ := qsumMap (fun a => DQ.mk (Nat.mul S S) nl(0) (Nat.mul a a)) ms

/-- `main = fv P vol - P mom (k fps + fv sc)` of `ds4Cut`. -/
def cutMain (G : List (List Nat)) (S : Nat) (ms : List Nat) (m : Nat) : DQ :=
  qsub (qmul (qmul (qgv G (nodeN S ms)) (cutP S ms)) (cutVol S (ds4LenN ms) m))
    (qmul (qmul (cutP S ms) (cutMom S (ds4LenN ms) m))
      (qadd (qmul (DQ.mk (ds4LenN ms) nl(0) nl(1)) (cutFps G (nodeN S ms)))
        (qmul (qgv G (nodeN S ms)) (cutSc S ms))))

/-- `err = 10⁻⁶ |P vol - P mom sc| + efp k P |mom|` of `ds4Cut`. -/
def cutErr (S : Nat) (ms : List Nat) (m : Nat) : DQ :=
  qadd (qmul qerr (qabs (qsub (qmul (cutP S ms) (cutVol S (ds4LenN ms) m))
      (qmul (qmul (cutP S ms) (cutMom S (ds4LenN ms) m)) (cutSc S ms)))))
    (qmul (qmul (qmul (cutEfp (nodeN S ms)) (DQ.mk (ds4LenN ms) nl(0) nl(1))) (cutP S ms))
      (qabs (cutMom S (ds4LenN ms) m)))

/-- `rem = pmax / (8 S²) · vol · (150 k² + 40 k sa + 8 (sa² + sa2))` of `ds4Cut`. -/
def cutRem (S : Nat) (ms : List Nat) (m : Nat) : DQ :=
  qmul (qmul (qmul (cutPmax S ms) (DQ.mk nl(1) nl(0) (Nat.mul nl(8) (Nat.mul S S)))) (cutVol S (ds4LenN ms) m))
    (qadd (qadd (DQ.mk (Nat.mul (Nat.mul (ds4LenN ms) (ds4LenN ms)) nl(150)) nl(0) nl(1))
        (qmul (DQ.mk (Nat.mul (Nat.mul nl(2) (ds4LenN ms)) nl(20)) nl(0) nl(1)) (cutSa S ms)))
      (qmul (DQ.mk nl(8) nl(0) nl(1)) (qadd (qmul (cutSa S ms) (cutSa S ms)) (cutSa2 S ms))))

/-- Lemma M2 for the cut sub-box with cells `ms` of width `1/S`, clipped part `Σ v ≤ m`. -/
def cutQ (G : List (List Nat)) (S : Nat) (ms : List Nat) (m : Nat) : DQ × DQ :=
  (qsub (qsub (cutMain G S ms m) (cutErr S ms m)) (cutRem S ms m),
    qadd (qadd (cutMain G S ms m) (cutErr S ms m)) (cutRem S ms m))

/-! ## Boxes -/

/-- `List.zipWith (fun c j => 4 c + j)`. -/
def zip4 (b : List Nat) : List Nat → List Nat :=
  @List.rec Nat (fun _ => List Nat → List Nat) (fun _ => [])
    (fun c _ ih js => @List.rec Nat (fun _ => List Nat) [] (fun j js' _ => Nat.add (Nat.mul nl(4) c) j :: ih js') js) b

/-- The `4^k` offset vectors (as `ds4Offsets`). -/
def offsN (k : Nat) : List (List Nat) :=
  @Nat.rec (fun _ => List (List Nat)) [[]]
    (fun _ ih => List.append (List.map (List.cons nl(0)) ih) (List.append (List.map (List.cons nl(1)) ih)
      (List.append (List.map (List.cons nl(2)) ih) (List.map (List.cons nl(3)) ih)))) k

/-- One sub-box of a cut box: empty, uncut or cut (`ds4Sub`). -/
def subQ (G : List (List Nat)) (b js : List Nat) : DQ × DQ :=
  @Bool.rec (fun _ => DQ × DQ)
    (@Bool.rec (fun _ => DQ × DQ)
      (cutQ G nl(2564) (zip4 b js) (Nat.sub nl(1448) (ds4SumN (zip4 b js))))
      (uncutQ G nl(2564) (zip4 b js))
      (Nat.ble (ds4LenN b) (Nat.sub nl(1448) (ds4SumN (zip4 b js)))))
    (DQ.mk nl(0) nl(0) nl(1), DQ.mk nl(0) nl(0) nl(1))
    (Nat.beq (Nat.sub nl(1448) (ds4SumN (zip4 b js))) nl(0))

/-- The scale of the floors: `10^30`. -/
def ds4D : Nat := nl(1000000000000000000000000000000)

/-- Componentwise sum of pairs. -/
def addPN (x y : Nat × Nat) : Nat × Nat := (Nat.add x.1 y.1, Nat.add x.2 y.2)

/-- `Σ ⌊10^30 c · (lo or hi)⌋` over the sub-boxes `js ∈ l` of a cut box. -/
def cutSum (G : List (List Nat)) (c : DQ) (b : List Nat) (l : List (List Nat)) : Nat × Nat :=
  @List.rec (List Nat) (fun _ => Nat × Nat) (nl(0), nl(0))
    (fun js _ ih => addPN (qfloor ds4D (qmul c (@Bool.rec (fun _ => DQ) (subQ G b js).2 (subQ G b js).1
      (Nat.ble c.n c.p)))) ih) l

/-- `⌊10^30 · ds4BoxTerm⌋` (summed over the sub-boxes for a cut box) for the coefficient `c`. -/
def boxTermN (G : List (List Nat)) (c : DQ) (b : List Nat) : Nat × Nat :=
  @Bool.rec (fun _ => Nat × Nat)
    (cutSum G c b (offsN (ds4LenN b)))
    (qfloor ds4D (qmul c (@Bool.rec (fun _ => DQ) (uncutQ G nl(641) b).2 (uncutQ G nl(641) b).1
      (Nat.ble c.n c.p))))
    (Nat.ble (Nat.add (ds4SumN b) (ds4LenN b)) nl(362))

/-- The storage field of a sorted cell list (S2-core layout). -/
def fieldOf (T1 : Nat) (T2 T3 T4 : List Nat) : List Nat → Nat
  | [a] => ds4F1 T1 a
  | [a, b] => ds4F2 (ds4Nth T2 (Nat.sub a nl(83))) b
  | [a, b, c] => ds4F3 (ds4Nth T3 (Nat.sub a nl(83))) (Nat.mul nl(113) (Nat.sub b nl(83))) c
  | [a, b, c, d] => ds4F4 (ds4Nth T4 (Nat.sub a nl(83)))
      (Nat.add (Nat.mul nl(450) (Nat.sub b nl(83))) (Nat.mul nl(30) (Nat.sub c nl(83)))) d
  | _ => nl(275377906944)

/-- `min (fd - 2^38) 10^9`: the clamped field. -/
def clampF (fd : Nat) : Nat := ds4MinN (Nat.sub fd nl(274877906944)) nl(1000000000)

/-- The coefficient `c = τ b / (10^8 · dsSym b)` of a box (negated table when `neg`). -/
def coefN (neg : Bool) (T1 : Nat) (T2 T3 T4 : List Nat) (b : List Nat) : DQ :=
  @Bool.rec (fun _ => DQ)
    (DQ.mk (Nat.sub (clampF (fieldOf T1 T2 T3 T4 b)) nl(500000000))
      (Nat.sub nl(500000000) (clampF (fieldOf T1 T2 T3 T4 b))) (Nat.mul nl(100000000) (ds4SymN b)))
    (DQ.mk (Nat.sub nl(500000000) (clampF (fieldOf T1 T2 T3 T4 b)))
      (Nat.sub (clampF (fieldOf T1 T2 T3 T4 b)) nl(500000000)) (Nat.mul nl(100000000) (ds4SymN b)))
    neg

/-- The pair `(P, N)` of one mark box: `P - N ≤ 10^30 · ds4BoxTerm τ (gridF G) b`. -/
def boxLB (neg : Bool) (G : List (List Nat)) (T1 : Nat) (T2 T3 T4 : List Nat) (b : List Nat) : Nat × Nat :=
  boxTermN G (coefN neg T1 T2 T3 T4 b) b

/-- The positive part `P` of `boxLB`. -/
def boxP (neg : Bool) (G : List (List Nat)) (T1 : Nat) (T2 T3 T4 : List Nat) (b : List Nat) : Nat :=
  (boxLB neg G T1 T2 T3 T4 b).1

/-- The negative part `N` of `boxLB`. -/
def boxN (neg : Bool) (G : List (List Nat)) (T1 : Nat) (T2 T3 T4 : List Nat) (b : List Nat) : Nat :=
  (boxLB neg G T1 T2 T3 T4 b).2

/-! ## Chunks -/

/-- The mark boxes `pre ++ [c] ++ rest` (sum `≤ 361`, `rest` of `r` sorted cells `≥ c`) with `c ∈ [lo, hi)`:
`Σ g` (the loop of `ds4BoxSum` at the prefix `pre`). -/
def mSum (g : List Nat → Nat) (r : Nat) (pre : List Nat) (lo hi : Nat) : Nat :=
  ds4LoopSum (fun c => ds4BoxSum g r c nl(0) (Nat.sub (Nat.sub nl(361) (ds4SumN pre)) c) (ds4Snoc pre c)) lo hi

/-! ## The grid checks of `ds4GridOK` -/

/-- `f i = 10^24` (rows `10624 … 21248`). -/
def gridInit (G : List (List Nat)) (i : Nat) : Bool := Nat.beq (gridF G i) nl(1000000000000000000000000)

/-- `f i = f (i - 1) + (j f (j - 1) + (j - 1) f j) / (2 j (j - 1))`, `j = i - 10624` (rows `21249 … 82048`). -/
def gridStep (G : List (List Nat)) (i : Nat) : Bool :=
  Nat.beq (gridF G i)
    (Nat.add (gridF G (Nat.sub i nl(1)))
      (Nat.div
        (Nat.add (Nat.mul (Nat.sub i nl(10624)) (gridF G (Nat.sub (Nat.sub i nl(10624)) nl(1))))
          (Nat.mul (Nat.sub (Nat.sub i nl(10624)) nl(1)) (gridF G (Nat.sub i nl(10624)))))
        (Nat.mul (Nat.mul nl(2) (Nat.sub i nl(10624))) (Nat.sub (Nat.sub i nl(10624)) nl(1)))))

end

end Goldbach.DS4Mean
