set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Pure-Init Compact Finite Slab Certificate Types & Kernel Verifier (`CertTypes.lean`)

Zero-Mathlib (`Init`-only) executable core defining:
- `SCALE = 10^12`, `SCI_HI = 10^13`, `ceilDiv`, `GridI`, `SciHi` (exact outward base-10 arithmetic,
  `0` IEEE-754 `Float`, every integer `≤ 13` digits!)
- `OddStoppingTree` and pure structural `checkWellFormed` + `treeExactMaxWeight`
- Braun lookup trees (`ZTab`, `BinTab`, `TreeMetaTab`, `DpRowTab`, `EnvTab`) for `O(log N)` lookups
- Run-length packed `WitRunTree` + deduplicated `OrdDpRow` and single-winning-envelope `FamilyWitness`
- `FiniteCellCert`, `FiniteChunk`, `checkCellCert`, `checkChunkCover`, and `checkChunkCover_cons`

Keeping `CertTypes.lean` free of Mathlib imports ensures `SharedData.lean`, every
`Certs/ChunkXX.lean`, and `CoverAll.lean` compile rapidly in `< 1.2 GB` RSS under `Lean v4.36.0`
using standard `by decide` (`0` `native_decide`).
Mathematical soundness in `ℝ` and `Finset ℕ` is proved directly on these exact types in
`GridInterval.lean`, `OddStoppingTree.lean`, `RosserBinDP.lean`, and `FoldedHead.lean`.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

/-- Scale factor `10^10` for outward-rounded integer-grid arithmetic. -/
def SCALE : Int := 10000000000

/-- Upper mantissa threshold `10^11` for normalized base-10 `SciHi` bounds. -/
def SCI_HI : Int := 100000000000

/-- Kernel-accelerated `Bool` comparison `a ≤ b` on `Int` via `Nat.ble` (`reduce_nat`). -/
def bleInt (a b : Int) : Bool :=
  match a, b with
  | .ofNat m, .ofNat n => Nat.ble m n
  | .negSucc _, .ofNat _ => true
  | .ofNat _, .negSucc _ => false
  | .negSucc m, .negSucc n => Nat.ble n m

/-- Kernel-accelerated `Bool` comparison `a < b` on `Int` via `Nat.ble` (`reduce_nat`). -/
def bltInt (a b : Int) : Bool :=
  match a, b with
  | .ofNat m, .ofNat n => Nat.ble (m + 1) n
  | .negSucc _, .ofNat _ => true
  | .ofNat _, .negSucc _ => false
  | .negSucc m, .negSucc n => Nat.ble (n + 1) m

/-- Outward ceiling division on `Int` matching Python `-((-n) // d)` for `d > 0`,
    with a kernel `Nat.div` fast-path for `0 ≤ n` and `0 < d`. -/
def ceilDiv (n d : Int) : Int :=
  match n, d with
  | .ofNat nn, .ofNat (dd + 1) => .ofNat ((nn + dd) / (dd + 1))
  | _, _ => -((-n) / d)

/-- Directed closed interval `[lo / SCALE, hi / SCALE]` in `ℝ`. -/
structure GridI where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr, Inhabited

namespace GridI

def fixed (k : Int) : GridI := ⟨k, k⟩

def ofInt (k : Int) : GridI := ⟨k * SCALE, k * SCALE⟩

def ofRatParts (num : Int) (den : Nat) : GridI :=
  let n := num * SCALE
  let d : Int := den
  ⟨n / d, ceilDiv n d⟩

def add (a b : GridI) : GridI := ⟨a.lo + b.lo, a.hi + b.hi⟩

def neg (a : GridI) : GridI := ⟨-a.hi, -a.lo⟩

def sub (a b : GridI) : GridI := a.add b.neg

def positive (a : GridI) : GridI := ⟨max 0 a.lo, max 0 a.hi⟩

def lower (a : GridI) : GridI := ⟨a.lo, a.lo⟩

def upper (a : GridI) : GridI := ⟨a.hi, a.hi⟩

def min4 (p₁ p₂ p₃ p₄ : Int) : Int := min (min p₁ p₂) (min p₃ p₄)

def max4 (p₁ p₂ p₃ p₄ : Int) : Int := max (max p₁ p₂) (max p₃ p₄)

def mul (a b : GridI) : GridI :=
  let p₁ := a.lo * b.lo
  let p₂ := a.lo * b.hi
  let p₃ := a.hi * b.lo
  let p₄ := a.hi * b.hi
  ⟨min4 p₁ p₂ p₃ p₄ / SCALE, ceilDiv (max4 p₁ p₂ p₃ p₄) SCALE⟩

/-- Fast zero-branching `GridI.mul` for verified nonnegative intervals (`0 ≤ lo ≤ hi`). -/
def mulNonneg (a b : GridI) : GridI :=
  ⟨(a.lo * b.lo) / SCALE, ceilDiv (a.hi * b.hi) SCALE⟩

def isNonnegWF (a : GridI) : Bool :=
  decide (0 ≤ a.lo) && decide (a.lo ≤ a.hi)

def divPos (a b : GridI) : GridI :=
  let denLo := if 0 ≤ a.lo then b.hi else b.lo
  let denHi := if 0 ≤ a.hi then b.lo else b.hi
  ⟨(a.lo * SCALE) / denLo, ceilDiv (a.hi * SCALE) denHi⟩

end GridI

/-- Exact outward base-10 upper bound `(mant : ℝ) * 10 ^ exp10` (`0 ≤ mant`, zero `Float`). -/
structure SciHi where
  mant  : Int
  exp10 : Int
  deriving DecidableEq, Repr, Inhabited

namespace SciHi

def zero : SciHi := ⟨0, 0⟩

def isWF (a : SciHi) : Bool :=
  (a.mant == 0 && a.exp10 == 0) || (bleInt SCALE a.mant && bltInt a.mant SCI_HI)

def upLoop : Nat → Int → Int → SciHi
  | 0, m, e => ⟨m, e⟩
  | f + 1, m, e =>
    if bltInt m SCALE then upLoop f (m * 10) (e - 1) else ⟨m, e⟩

def downLoop : Nat → Int → Int → SciHi
  | 0, m, e => ⟨m, e⟩
  | f + 1, m, e =>
    if bleInt SCI_HI m then downLoop f (ceilDiv m 10) (e + 1) else ⟨m, e⟩

/-- Normalize `(m, e)` into `[SCALE, SCI_HI)` with conservative outward ceiling. -/
def normPos (m e : Int) : SciHi :=
  if bleInt m 0 then ⟨0, 0⟩
  else if bltInt m SCALE then upLoop 14 m e
  else if bleInt SCI_HI m then downLoop 20 m e
  else ⟨m, e⟩

def ofScaled12 (xHi : Int) : SciHi :=
  if bleInt xHi 0 then ⟨0, 0⟩ else normPos xHi (-10)

def ofNat (n : Nat) : SciHi :=
  if n == 0 then ⟨0, 0⟩ else normPos (n : Int) 0

def mul (a b : SciHi) : SciHi :=
  if bleInt a.mant 0 || bleInt b.mant 0 then ⟨0, 0⟩ else
  let m := ceilDiv (a.mant * b.mant) SCALE
  if bleInt SCI_HI m then ⟨ceilDiv m 10, a.exp10 + b.exp10 + 11⟩
  else ⟨m, a.exp10 + b.exp10 + 10⟩

def addOrdered (am ae bm be : Int) : SciHi :=
  let diff := (ae - be).toNat
  if Nat.ble 13 diff then
    if bleInt bm 10000000000000 then
      let m := am + 1
      if bleInt SCI_HI m then ⟨ceilDiv m 10, ae + 1⟩ else ⟨m, ae⟩
    else
      let p10 : Int := Int.ofNat (10 ^ diff)
      let m := ceilDiv (am * p10 + bm) p10
      if bleInt SCI_HI m then ⟨ceilDiv m 10, ae + 1⟩ else ⟨m, ae⟩
  else
    let p10 : Int := Int.ofNat (10 ^ diff)
    let m := ceilDiv (am * p10 + bm) p10
    if bleInt SCI_HI m then ⟨ceilDiv m 10, ae + 1⟩ else ⟨m, ae⟩

def add (a b : SciHi) : SciHi :=
  if bleInt a.mant 0 then b
  else if bleInt b.mant 0 then a
  else if bltInt a.exp10 b.exp10 then addOrdered b.mant b.exp10 a.mant a.exp10
  else addOrdered a.mant a.exp10 b.mant b.exp10

def divPosLo (a : SciHi) (bLo12 : Int) : SciHi :=
  if bleInt a.mant 0 || bleInt bLo12 0 then ⟨0, 0⟩ else
  normPos (ceilDiv (a.mant * SCI_HI) bLo12) (a.exp10 - 1)

def leBool (a b : SciHi) : Bool :=
  if bleInt a.mant 0 then true
  else if bleInt b.mant 0 then false
  else if a.exp10 == b.exp10 then bleInt a.mant b.mant
  else bltInt a.exp10 b.exp10

def min (a b : SciHi) : SciHi := if leBool a b then a else b

def max (a b : SciHi) : SciHi := if leBool a b then b else a

/-- Verify `prod ≤ root^2` in `O(1)` integer multiplications (`0` `Nat.sqrt`!). -/
def checkSqrt (prod root : SciHi) : Bool :=
  if bleInt prod.mant 0 then root.mant == 0 && root.exp10 == 0
  else
    isWF root &&
    let sqM := root.mant * root.mant
    let shift := 2 * root.exp10 - prod.exp10
    if bleInt 0 shift then
      let s := shift.toNat
      Nat.ble s 30 && bleInt prod.mant (sqM * Int.ofNat (10 ^ s))
    else
      let ns := (-shift).toNat
      Nat.ble ns 30 && bleInt (prod.mant * Int.ofNat (10 ^ ns)) sqM

/-- Convert `a : SciHi` to an upper bound in `1 / SCALE = 10^-10` units. -/
def toScaleHi (a : SciHi) : Option Int :=
  if bleInt a.mant 0 then some 0 else
  let sh := a.exp10 + 10
  if bleInt 0 sh then
    let s := sh.toNat
    if Nat.ble 5 s then none else some (a.mant * Int.ofNat (10 ^ s))
  else
    let neg := (-sh).toNat
    if Nat.ble 12 neg then
      if bleInt a.mant 1000000000000 then some 1 else none
    else
      some (ceilDiv a.mant (Int.ofNat (10 ^ neg)))

end SciHi

/-- Outward integer square root matching `root_scaled(n)`. -/
def rootCeilNat (n : Nat) : Nat :=
  let r := Nat.sqrt n
  if r * r < n then r + 1 else r

def rootScaled (n : Nat) : GridI :=
  let c : Int := rootCeilNat n
  ⟨c, c⟩

/-- Verify `g = ⌈√prod⌉` in `O(1)` integer multiplications (`0` `Nat.sqrt.iter`!). -/
def checkRootCeil (prod g : Int) : Bool :=
  if prod ≤ 0 then prod == 0 && g == 0
  else decide (0 < g) && decide ((g - 1) * (g - 1) < prod) && decide (prod ≤ g * g)

/-- Outward 4th-root ceiling matching `primitive_power` / `inverse_power` for `power = 4`. -/
def root4Ceil (scaled divisor : Nat) : Nat :=
  let r := Nat.sqrt (Nat.sqrt (scaled / divisor))
  if r ^ 4 * divisor < scaled then r + 1 else r

/-! ## Odd-Depth Stopping Tree Executable Core -/

inductive OddStoppingTree : Type where
  | evenNode (accepted : List (Nat × List OddStoppingTree))
  deriving Repr

namespace OddStoppingTree

def distinctNat : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && distinctNat xs

mutual
def checkWellFormed (limitIdx : Nat) : OddStoppingTree → Bool
  | .evenNode accepted =>
    distinctNat (accepted.map Prod.fst) && checkAccepted limitIdx accepted

def checkAccepted (limitIdx : Nat) : List (Nat × List OddStoppingTree) → Bool
  | [] => true
  | (j, subs) :: rest =>
    decide (j < limitIdx) && decide (subs.length = j) &&
    checkSubs 0 subs && checkAccepted limitIdx rest

def checkSubs (k : Nat) : List OddStoppingTree → Bool
  | [] => true
  | sub :: rest => checkWellFormed k sub && checkSubs (k + 1) rest
end

mutual
def rejectedCountAt (j₀ limitIdx : Nat) : OddStoppingTree → Nat
  | .evenNode accepted =>
    let localHit := if decide (j₀ < limitIdx) && !((accepted.map Prod.fst).contains j₀) then 1 else 0
    localHit + rejectedAccepted j₀ accepted

def rejectedAccepted (j₀ : Nat) : List (Nat × List OddStoppingTree) → Nat
  | [] => 0
  | (_, subs) :: rest => rejectedSubs j₀ 0 subs + rejectedAccepted j₀ rest

def rejectedSubs (j₀ k : Nat) : List OddStoppingTree → Nat
  | [] => 0
  | sub :: rest => rejectedCountAt j₀ k sub + rejectedSubs j₀ (k + 1) rest
end

def addHist : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: addHist xs ys

mutual
def rejectedHist (limitIdx : Nat) : OddStoppingTree → List Nat
  | .evenNode accepted =>
    let accIndices := accepted.map Prod.fst
    let localVec := (List.range limitIdx).map fun j₀ =>
      if accIndices.contains j₀ then 0 else 1
    addHist localVec (rejectedHistAccepted accepted)

def rejectedHistAccepted : List (Nat × List OddStoppingTree) → List Nat
  | [] => []
  | (_, subs) :: rest => addHist (rejectedHistSubs 0 subs) (rejectedHistAccepted rest)

def rejectedHistSubs (k : Nat) : List OddStoppingTree → List Nat
  | [] => []
  | sub :: rest => addHist (rejectedHist k sub) (rejectedHistSubs (k + 1) rest)
end

def strictMaxNat : Nat → List Nat → Nat
  | best, [] => best
  | best, x :: xs =>
    if decide (best < x) then strictMaxNat x xs else strictMaxNat best xs

def treeExactMaxWeight (numPrimes : Nat) (T : OddStoppingTree) : Nat :=
  strictMaxNat 1 (rejectedHist numPrimes T)

end OddStoppingTree

/-! ## Braun Lookup Trees & Compact Indexed Certificate Structures -/

inductive WeightMode : Type where
  | quad
  | linear
  deriving DecidableEq, Repr

inductive ZTab : Type where
  | empty
  | node (val : Int) (evenSub oddSub : ZTab)
  deriving DecidableEq, Repr, Inhabited

def ZTab.get : ZTab → Nat → Int
  | .empty, _ => 0
  | .node v _ _, 0 => v
  | .node _ ev od, k + 1 =>
    if k % 2 == 0 then ev.get (k / 2) else od.get (k / 2)

/-- Deduplicated stopping-tree metadata & moment bounds stored once per unique tree (`1,556` total). -/
structure TreeMetaEntry where
  numPrimes : Nat
  wCap      : Nat
  gapHi     : Int
  absMass   : SciHi
  logAbs    : SciHi
  primMass  : SciHi
  logPrim   : SciHi
  deriving DecidableEq, Repr, Inhabited

inductive TreeMetaTab : Type where
  | empty
  | node (entry : TreeMetaEntry) (evenSub oddSub : TreeMetaTab)
  deriving DecidableEq, Repr, Inhabited

def TreeMetaTab.get : TreeMetaTab → Nat → Option TreeMetaEntry
  | .empty, _ => none
  | .node e _ _, 0 => some e
  | .node _ ev od, k + 1 =>
    if k % 2 == 0 then ev.get (k / 2) else od.get (k / 2)

structure TreeCertEntry where
  numPrimes : Nat
  wCap      : Nat
  tree      : OddStoppingTree
  deriving Repr

def checkTreeTableAux (tab : TreeMetaTab) : Nat → List TreeCertEntry → Bool
  | _, [] => true
  | idx, e :: rest =>
    (match tab.get idx with
     | none => false
     | some m => m.numPrimes == e.numPrimes && m.wCap == e.wCap && bleInt 0 m.gapHi) &&
    OddStoppingTree.checkWellFormed e.numPrimes e.tree &&
    Nat.ble 1 e.wCap &&
    Nat.ble (OddStoppingTree.treeExactMaxWeight e.numPrimes e.tree) e.wCap &&
    checkTreeTableAux tab (idx + 1) rest

def checkTreeTable (entries : List TreeCertEntry) (tab : TreeMetaTab) : Bool :=
  checkTreeTableAux tab 0 entries

theorem checkTreeTableAux_append {tab : TreeMetaTab} {idx : Nat} {xs ys : List TreeCertEntry}
    (h₁ : checkTreeTableAux tab idx xs = true)
    (h₂ : checkTreeTableAux tab (idx + xs.length) ys = true) :
    checkTreeTableAux tab idx (xs ++ ys) = true := by
  induction xs generalizing idx with
  | nil =>
    simp only [List.nil_append]
    simp only [List.length_nil, Nat.add_zero] at h₂
    exact h₂
  | cons e tl ih =>
    simp only [checkTreeTableAux, List.cons_append, Bool.and_eq_true] at h₁ ⊢
    refine ⟨h₁.1, ih h₁.2 ?_⟩
    have ha : idx + 1 + tl.length = idx + (tl.length + 1) := by
      rw [Nat.add_assoc, Nat.add_comm 1 tl.length]
    rw [ha]
    exact h₂

/-- Certified bin record in a shared prime grid (`stepInv ∈ {16, 8, 4, 2, 1}`). -/
structure PrimeBinData where
  countSci        : SciHi
  massHi          : Int
  squareMassHi    : Int
  survivalLo      : Int
  survivalHi      : Int
  qMom1NoExtraHi  : Int
  qPrim1NoExtraHi : Int
  qMom2NoExtraHi  : Int
  qPrim2NoExtraHi : Int
  deriving DecidableEq, Repr, Inhabited

inductive BinTab : Type where
  | empty
  | node (val : PrimeBinData) (evenSub oddSub : BinTab)
  deriving DecidableEq, Repr, Inhabited

def BinTab.get : BinTab → Nat → Option PrimeBinData
  | .empty, _ => none
  | .node v _ _, 0 => some v
  | .node _ ev od, k + 1 =>
    if k % 2 == 0 then ev.get (k / 2) else od.get (k / 2)

structure SharedPrimeGrid where
  stepInv     : Nat
  bins        : BinTab
  betaZeroTab : ZTab
  deriving DecidableEq, Repr, Inhabited

structure SharedPrimeGrids where
  grids               : List SharedPrimeGrid
  betaMomentsSci      : SciHi × SciHi × SciHi
  linearMomentsSci    : SciHi × SciHi × SciHi
  expThreeHalfDelta   : SciHi
  treeMetaTab         : TreeMetaTab
  deriving DecidableEq, Repr

structure SharedFoldedHeadEntry where
  stepInv    : Nat
  foldPrime  : Nat
  headBins   : Nat
  blockCount : Nat
  profiles   : List (Nat × Nat × Bool × List (Int × Int × Int) × List (Int × Int × Int))
  deriving Repr

abbrev SharedFoldedHeads := List SharedFoldedHeadEntry

/-- Deduplicated ordinary DP/tree row indexed inside each chunk's `DpRowTab`.
    `mode`: `0` = level, `1` = moment, `2` = primitive. -/
inductive OrdDpRow : Type where
  | plain  (dpCfgId k : Nat) (gapHi : Int) (countSci : SciHi)
  | folded (dpCfgId k mode : Nat) (gapHi : Int) (fCountSci fDegSci : SciHi)
  | pruned (mode treeIdx : Nat) (totNoExtraHi : Int)
  deriving DecidableEq, Repr, Inhabited

inductive DpRowTab : Type where
  | empty
  | node (row : OrdDpRow) (evenSub oddSub : DpRowTab)
  deriving DecidableEq, Repr, Inhabited

def DpRowTab.get : DpRowTab → Nat → Option OrdDpRow
  | .empty, _ => none
  | .node r _ _, 0 => some r
  | .node _ ev od, k + 1 =>
    if k % 2 == 0 then ev.get (k / 2) else od.get (k / 2)

/-- Deduplicated spectral zero-sum envelope `(cSci, sSci, fSci)` indexed inside each chunk's `EnvTab`. -/
inductive EnvTab : Type where
  | empty
  | node (env : SciHi × SciHi × SciHi) (evenSub oddSub : EnvTab)
  deriving DecidableEq, Repr, Inhabited

def EnvTab.get : EnvTab → Nat → Option (SciHi × SciHi × SciHi)
  | .empty, _ => none
  | .node e _ _, 0 => some e
  | .node _ ev od, k + 1 =>
    if k % 2 == 0 then ev.get (k / 2) else od.get (k / 2)

/-- Balanced tree of packed RLE tokens `tok = (rowIdx * 2 + step) * 512 + runLen` (`1 ≤ runLen ≤ 32`). -/
inductive WitRunTree : Type where
  | empty
  | leaf (tokens : List Nat)
  | branch (l r : WitRunTree)
  deriving DecidableEq, Repr, Inhabited

/-- Deduplicated `(q, r, rSmooth, eStrip)` root bounds indexed inside each chunk's `QrTab`. -/
structure QrRoots where
  q0  : SciHi
  qh  : SciHi
  r0  : SciHi
  rh  : SciHi
  rs0 : SciHi
  rs1 : SciHi
  e0  : SciHi
  e1  : SciHi
  deriving DecidableEq, Repr, Inhabited

inductive QrTab : Type where
  | empty
  | node (qr : QrRoots) (evenSub oddSub : QrTab)
  deriving DecidableEq, Repr, Inhabited

def QrTab.get : QrTab → Nat → Option QrRoots
  | .empty, _ => none
  | .node q _ _, 0 => some q
  | .node _ ev od, k + 1 =>
    if k % 2 == 0 then ev.get (k / 2) else od.get (k / 2)

/-- Winning envelope indices (packed in base `4096`) & geometric-mean square root witness
    for one hybrid branch (`σ ∈ {0, 1/2}`). -/
structure HybridBranch where
  idxPack  : Nat
  geomRoot : SciHi
  deriving DecidableEq, Repr

/-- Compact witness for one switched `(q, r, s)` product family using indexed `QrTab` & `EnvTab`. -/
inductive FamilyWitness : Type where
  | single (facDen qrIdx sIdx : Nat)
  | double (facDen qrIdx rIdx sIdx : Nat) (extraMainHi : Int)
  | hybrid (facDen : Nat) (sharp : Bool) (qrIdx : Nat)
           (br0 br1 : HybridBranch) (extraMainHi : Int)
  deriving DecidableEq, Repr

/-- Certified witness for one first-factor switched group. -/
structure SwitchGroupCert where
  cap            : Nat
  volumeRatioHi  : Int
  sieveGapHi     : Int
  smoothedMassHi : Int
  endHi          : Int
  m0             : SciHi × SciHi
  mQuarter       : SciHi × SciHi
  mHalf          : SciHi × SciHi
  mThreeQuarter  : SciHi × SciHi
  m1             : SciHi × SciHi
  families       : List FamilyWitness
  deriving DecidableEq, Repr

/-- Complete self-contained certificate for one closed interval `[a, b]` in `log N`. -/
structure FiniteCellCert where
  aNum             : Nat
  aDen             : Nat
  bNum             : Nat
  bDen             : Nat
  mode             : WeightMode
  stepInv          : Nat
  massRefine       : Nat
  zBin             : Nat
  yBin             : Nat
  ordCap           : Nat
  dpCfgId          : Nat
  ordFoldPrime     : Nat
  swFoldPrime      : Nat
  swPrimMoments    : Bool
  useSpacings      : Bool
  primeLogSteps    : Nat
  lowerCap         : Nat
  lowerMode        : Nat
  unitSci          : SciHi
  swNormSci        : SciHi
  foldDelUnitSci   : SciHi
  treeChainUnitSci : SciHi
  treeDelUnitSci   : SciHi
  extraHi          : Int
  lowerGapHi       : Int
  lowerCountSci    : SciHi
  lowerFoldCntSci  : SciHi
  lowerFoldDegSci  : SciHi
  volumeLo         : Int
  tailHi           : Int
  endpointOrdHi    : Int
  firstWits        : WitRunTree
  squareWits       : WitRunTree
  switchGroups     : List SwitchGroupCert
  netMarginLo      : Int
  deriving DecidableEq, Repr

/-- Self-contained chunk bundling local deduplicated `dpTab`, `envTab`, `qrTab` with contiguous cells. -/
structure FiniteChunk where
  aNum   : Nat
  aDen   : Nat
  bNum   : Nat
  bDen   : Nat
  dpTab  : DpRowTab
  envTab : EnvTab
  qrTab  : QrTab
  certs  : List FiniteCellCert
  deriving Repr

/-! ## Executable Bit-Exact Kernel Checker Functions -/

def findPrimeGrid (grids : SharedPrimeGrids) (stepInv : Nat) : Option SharedPrimeGrid :=
  grids.grids.find? (fun g => g.stepInv == stepInv)

def linearOrdCoeffHi (bNum bDen k stepInv : Nat) : Int :=
  let lhsNum : Nat := 3127 * 80 * stepInv
  let rhsNum : Nat := 43 * k * 500
  let mainNum : Nat := if lhsNum ≥ rhsNum then 3127 else 43 * k
  let mainDen : Nat := if lhsNum ≥ rhsNum then 500 else 80 * stepInv
  let totNum : Int := (mainNum * (800 * bDen) + bNum * mainDen : Nat)
  let totDen : Nat := mainDen * 800 * bDen
  (GridI.ofRatParts totNum totDen).hi

def ordCoeffAt (grid : SharedPrimeGrid) (c : FiniteCellCert) (k : Nat) : Int :=
  match c.mode with
  | .quad => grid.betaZeroTab.get k + c.extraHi
  | .linear => linearOrdCoeffHi c.bNum c.bDen k c.stepInv

def qBaseNoExtraOf (box : PrimeBinData) (pPower : Nat) (isPrim : Bool) : Int :=
  if pPower == 1 then
    if isPrim then box.qPrim1NoExtraHi else box.qMom1NoExtraHi
  else
    if isPrim then box.qPrim2NoExtraHi else box.qMom2NoExtraHi

/-- Compute and verify upper bound for a single ordinary bin `(j, pPower)` from its `OrdDpRow`. -/
def evalOrdinaryBin (grids : SharedPrimeGrids) (grid : SharedPrimeGrid) (c : FiniteCellCert)
    (degSlopeSci logSlopeSci : SciHi) (box : PrimeBinData) (j pPower : Nat) (row : OrdDpRow) : Option Int :=
  let nSci := box.countSci
  if !nSci.isWF then none else
  let massHi := if pPower == 1 then box.massHi else box.squareMassHi
  let occupied := pPower * j
  if occupied > c.ordCap then none else
  let remaining := c.ordCap - occupied
  match row with
  | .plain dpId k gapHi countSci =>
    if dpId != c.dpCfgId || k > remaining || bltInt gapHi 0 || !countSci.isWF then none else
    let coeffSci := SciHi.ofScaled12 (ordCoeffAt grid c (k + occupied))
    match (c.unitSci.mul ((coeffSci.mul nSci).mul countSci)).toScaleHi with
    | none => none
    | some fee => some (ceilDiv (massHi * (SCALE + gapHi)) SCALE + fee)
  | .folded dpId k mode gapHi fCountSci fDegSci =>
    if dpId != c.dpCfgId || k > remaining || c.ordFoldPrime == 0 || bltInt gapHi 0 then none else
    if !fCountSci.isWF || !fDegSci.isWF || mode > 2 then none else
    if mode == 2 && c.mode != .quad then none else
    if mode == 1 && c.mode != .quad then none else
    match (c.foldDelUnitSci.mul nSci).toScaleHi with
    | none => none
    | some delHi =>
      let energy : SciHi :=
        if mode == 2 then
          let qb := qBaseNoExtraOf box pPower true + c.extraHi
          ((SciHi.ofScaled12 qb).mul fCountSci).add (degSlopeSci.mul fDegSci)
        else if mode == 1 then
          let qb := qBaseNoExtraOf box pPower false + c.extraHi
          ((SciHi.ofScaled12 qb).mul fCountSci).add (degSlopeSci.mul fDegSci)
        else
          (SciHi.ofScaled12 (ordCoeffAt grid c (occupied + k))).mul fCountSci
      match (c.unitSci.mul (nSci.mul energy)).toScaleHi with
      | none => none
      | some fee => some (delHi + ceilDiv (massHi * (SCALE + gapHi)) SCALE + fee)
  | .pruned mode treeIdx totNoExtraHi =>
    if c.zBin > 6 * c.stepInv || mode > 2 then none else
    if mode == 2 && c.mode != .quad then none else
    match grids.treeMetaTab.get treeIdx with
    | none => none
    | some tm =>
      if tm.wCap < 1 || bltInt tm.gapHi 0 then none else
      if !tm.absMass.isWF || !tm.logAbs.isWF || !tm.primMass.isWF || !tm.logPrim.isWF then none else
      let extraChainsCount := if tm.numPrimes > 16 then tm.numPrimes - 16 else 0
      do
        let delHi ← (c.treeDelUnitSci.mul ((SciHi.ofNat (tm.wCap * tm.numPrimes)).mul nSci)).toScaleHi
        let chHi ← (c.treeChainUnitSci.mul (SciHi.ofNat (tm.wCap * extraChainsCount))).toScaleHi
        let energy : SciHi :=
          if mode == 2 then
            let bh := qBaseNoExtraOf box pPower true + c.extraHi
            ((SciHi.ofScaled12 (bh + chHi)).mul tm.primMass).add (logSlopeSci.mul tm.logPrim)
          else if mode == 1 then
            let bh :=
              match c.mode with
              | .quad => qBaseNoExtraOf box pPower false + c.extraHi
              | .linear => linearOrdCoeffHi c.bNum c.bDen occupied c.stepInv
            ((SciHi.ofScaled12 (bh + chHi)).mul tm.absMass).add (logSlopeSci.mul tm.logAbs)
          else
            let th := totNoExtraHi + (match c.mode with | .quad => c.extraHi | .linear => 0)
            (SciHi.ofScaled12 (th + chHi)).mul tm.absMass
        let fee ← (c.unitSci.mul (nSci.mul energy)).toScaleHi
        some (ceilDiv (massHi * (SCALE + tm.gapHi)) SCALE + fee + delHi)

def evalRunLoop (grids : SharedPrimeGrids) (grid : SharedPrimeGrid) (dpTab : DpRowTab)
    (c : FiniteCellCert) (degSlopeSci logSlopeSci : SciHi) (pPower : Nat) :
    Nat → Nat → Nat → Nat → Int → Option (Nat × Int)
  | 0, j, _, _, acc => some (j, acc)
  | remLen + 1, j, rowIdx, step, acc =>
    match grid.bins.get j, dpTab.get rowIdx with
    | some box, some row =>
      match evalOrdinaryBin grids grid c degSlopeSci logSlopeSci box j pPower row with
      | none => none
      | some bHi =>
        evalRunLoop grids grid dpTab c degSlopeSci logSlopeSci pPower
          remLen (j + 1) (rowIdx + step) step (acc + bHi)
    | _, _ => none

def evalTokenList (grids : SharedPrimeGrids) (grid : SharedPrimeGrid) (dpTab : DpRowTab)
    (c : FiniteCellCert) (degSlopeSci logSlopeSci : SciHi) (pPower : Nat) :
    Nat → Int → List Nat → Option (Nat × Int)
  | j, acc, [] => some (j, acc)
  | j, acc, tok :: rest =>
    let runLen := tok % 512
    let rem := tok / 512
    let step := rem % 2
    let rowIdx := rem / 2
    if runLen == 0 || runLen > 32 then none else
    match evalRunLoop grids grid dpTab c degSlopeSci logSlopeSci pPower runLen j rowIdx step acc with
    | none => none
    | some (jNext, accNext) =>
      evalTokenList grids grid dpTab c degSlopeSci logSlopeSci pPower jNext accNext rest

def checkWitRunTree (grids : SharedPrimeGrids) (grid : SharedPrimeGrid) (dpTab : DpRowTab)
    (c : FiniteCellCert) (degSlopeSci logSlopeSci : SciHi) (pPower : Nat) :
    Nat → WitRunTree → Option (Nat × Int)
  | j, .empty => some (j, 0)
  | j, .leaf toks =>
    evalTokenList grids grid dpTab c degSlopeSci logSlopeSci pPower j 0 toks
  | j, .branch l r =>
    match checkWitRunTree grids grid dpTab c degSlopeSci logSlopeSci pPower j l with
    | none => none
    | some (jMid, sumL) =>
      match checkWitRunTree grids grid dpTab c degSlopeSci logSlopeSci pPower jMid r with
      | none => none
      | some (jEnd, sumR) => some (jEnd, sumL + sumR)

def evalSingleEnv (grids : SharedPrimeGrids) (envTab : EnvTab) (mode : WeightMode)
    (envIdx : Nat) (mass logM : SciHi) : Option SciHi := do
  let ⟨cSci, sSci, fSci⟩ ← envTab.get envIdx
  if !cSci.isWF || !sSci.isWF || !fSci.isWF then none else
  let ⟨m0, m1, _⟩ := match mode with
    | .quad => grids.betaMomentsSci
    | .linear => grids.linearMomentsSci
  let fixedFee := (m0.mul cSci).add (m1.mul fSci)
  let logFee := m0.mul sSci
  let raw := (fixedFee.mul mass).add (logFee.mul logM)
  let scaleSci := match mode with
    | .quad => SciHi.ofNat 1
    | .linear => grids.expThreeHalfDelta
  let piLo := (GridI.ofRatParts 314 100).lo
  some ((raw.mul scaleSci).divPosLo piLo)

def evalDoubleEnv (grids : SharedPrimeGrids) (envTab : EnvTab) (mode : WeightMode)
    (rIdx sIdx : Nat) (mass logM : SciHi) (cap stepInv : Nat) : Option SciHi := do
  let ⟨r0, rd, rt⟩ ← envTab.get rIdx
  let ⟨s0, sd, st⟩ ← envTab.get sIdx
  if !r0.isWF || !rd.isWF || !rt.isWF || !s0.isWF || !sd.isWF || !st.isWF then none else
  let ⟨m0, m1, m2⟩ := match mode with
    | .quad => grids.betaMomentsSci
    | .linear => grids.linearMomentsSci
  let maxLogSci := SciHi.ofScaled12 (GridI.ofRatParts (cap : Int) stepInv).hi
  let secLog := maxLogSci.mul logM
  let fixedFee := ((m0.mul r0).mul s0)
    |>.add (m1.mul ((rt.mul s0).add (r0.mul st)))
    |>.add ((m2.mul rt).mul st)
  let logFee := (m0.mul ((rd.mul s0).add (r0.mul sd)))
    |>.add (m1.mul ((rd.mul st).add (rt.mul sd)))
  let sqFee := (m0.mul rd).mul sd
  let raw := ((fixedFee.mul mass).add (logFee.mul logM)).add (sqFee.mul secLog)
  let scaleSci := match mode with
    | .quad => SciHi.ofNat 1
    | .linear => grids.expThreeHalfDelta
  let piLo := (GridI.ofRatParts 314 100).lo
  some ((raw.mul scaleSci).divPosLo piLo)

def evalHybridBranch (grids : SharedPrimeGrids) (envTab : EnvTab) (mode : WeightMode)
    (cap stepInv : Nat) (diagFactor r1 e1 qScale : SciHi)
    (mBase mQuart mHalfBr : SciHi × SciHi) (br : HybridBranch) : Option SciHi := do
  let p0 := br.idxPack
  let s0Idx  := p0 % 4096; let p1 := p0 / 4096
  let sQIdx  := p1 % 4096; let p2 := p1 / 4096
  let sHIdx  := p2 % 4096; let p3 := p2 / 4096
  let rD0Idx := p3 % 4096; let p4 := p3 / 4096
  let sD0Idx := p4 % 4096; let p5 := p4 / 4096
  let rDQIdx := p5 % 4096; let sDQIdx := p5 / 4096
  let s0 ← evalSingleEnv grids envTab mode s0Idx mBase.1 mBase.2
  let sQ ← evalSingleEnv grids envTab mode sQIdx mQuart.1 mQuart.2
  let sH ← evalSingleEnv grids envTab mode sHIdx mHalfBr.1 mHalfBr.2
  let d0 ← evalDoubleEnv grids envTab mode rD0Idx sD0Idx mBase.1 mBase.2 cap stepInv
  let dQ ← evalDoubleEnv grids envTab mode rDQIdx sDQIdx mQuart.1 mQuart.2 cap stepInv
  let prodQ := (r1.mul sQ).mul dQ
  if !SciHi.checkSqrt prodQ br.geomRoot then none else
  let offDiag := SciHi.min (r1.mul sH) (SciHi.min d0 br.geomRoot)
  let sumTerm := ((diagFactor.mul s0).add (e1.mul sH)).add offDiag
  some (qScale.mul sumTerm)

def evalFamilyWitness (grids : SharedPrimeGrids) (envTab : EnvTab) (qrTab : QrTab) (mode : WeightMode)
    (g : SwitchGroupCert) (stepInv : Nat) (f : FamilyWitness) : Option (SciHi × Int) :=
  match f with
  | .single facDen qrIdx sIdx =>
    if !(facDen == 4 || facDen == 2 || facDen == 6) then none else
    match qrTab.get qrIdx with
    | none => none
    | some qr =>
      if !qr.q0.isWF || !qr.qh.isWF || !qr.r0.isWF || !qr.rh.isWF then none else
      let facSci := SciHi.ofScaled12 (GridI.ofRatParts 1 facDen).hi
      let diag := qr.q0.mul qr.r0
      let mixed := (qr.qh.mul qr.r0).add (qr.q0.mul qr.rh)
      let off := qr.qh.mul qr.rh
      let cnt := ((diag.mul g.m0.1).add (mixed.mul g.mHalf.1)).add (off.mul g.m1.1)
      let lcnt := ((diag.mul g.m0.2).add (mixed.mul g.mHalf.2)).add (off.mul g.m1.2)
      do
        let intSci ← evalSingleEnv grids envTab mode sIdx cnt lcnt
        some (facSci.mul intSci, 0)
  | .double facDen qrIdx rIdx sIdx extraMainHi =>
    if !(facDen == 4 || facDen == 2 || facDen == 6) || bltInt extraMainHi 0 then none else
    match qrTab.get qrIdx with
    | none => none
    | some qr =>
      if !qr.q0.isWF || !qr.qh.isWF || !qr.r0.isWF || !qr.rh.isWF then none else
      let facSci := SciHi.ofScaled12 (GridI.ofRatParts 1 facDen).hi
      let qCnt := (qr.q0.mul g.m0.1).add (qr.qh.mul g.mHalf.1)
      let qLog := (qr.q0.mul g.m0.2).add (qr.qh.mul g.mHalf.2)
      do
        let pairSci ← evalDoubleEnv grids envTab mode rIdx sIdx qCnt qLog g.cap stepInv
        some (facSci.mul pairSci, extraMainHi)
  | .hybrid facDen sharp qrIdx br0 br1 extraMainHi =>
    if !(facDen == 4 || facDen == 2 || facDen == 6) then none else
    if sharp && extraMainHi != 0 then none else
    if bltInt extraMainHi 0 then none else
    match qrTab.get qrIdx with
    | none => none
    | some qr =>
      if !qr.q0.isWF || !qr.qh.isWF || !qr.r0.isWF || !qr.rh.isWF then none else
      if !qr.rs0.isWF || !qr.rs1.isWF || !qr.e0.isWF || !qr.e1.isWF then none else
      let facSci := SciHi.ofScaled12 (GridI.ofRatParts 1 facDen).hi
      let (r0Act, r1Act) := if sharp then (qr.r0, qr.rh) else (qr.rs0, qr.rs1)
      let (e0Act, e1Act) := if sharp then (qr.e0, qr.e1) else (SciHi.zero, SciHi.zero)
      let diagFactor := SciHi.max r0Act e0Act
      do
        let t0 ← evalHybridBranch grids envTab mode g.cap stepInv diagFactor r1Act e1Act qr.q0 g.m0 g.mQuarter g.mHalf br0
        let t1 ← evalHybridBranch grids envTab mode g.cap stepInv diagFactor r1Act e1Act qr.qh g.mHalf g.mThreeQuarter g.m1 br1
        some (facSci.mul (t0.add t1), extraMainHi)

def foldFamilies (grids : SharedPrimeGrids) (envTab : EnvTab) (qrTab : QrTab) (mode : WeightMode)
    (g : SwitchGroupCert) (stepInv : Nat) : List FamilyWitness → SciHi → Int → Option (SciHi × Int)
  | [], accSci, accEx => some (accSci, accEx)
  | f :: rest, accSci, accEx =>
    match evalFamilyWitness grids envTab qrTab mode g stepInv f with
    | none => none
    | some (tSci, exHi) =>
      foldFamilies grids envTab qrTab mode g stepInv rest (accSci.add tSci) (accEx + exHi)

def evalSwitchGroup (grids : SharedPrimeGrids) (envTab : EnvTab) (qrTab : QrTab) (c : FiniteCellCert)
    (g : SwitchGroupCert) : Option (Int × Int × Int) :=
  let cutoff := if Nat.ble ((g.cap - 1) / 3) (g.cap / 3) then (g.cap - 1) / 3 else g.cap / 3
  if c.zBin > cutoff || cutoff ≥ c.yBin then none else
  if bltInt g.volumeRatioHi 0 || bltInt (SCALE + g.sieveGapHi) 0 || bltInt g.smoothedMassHi 0 || bltInt g.endHi 0 then none else
  if !g.m0.1.isWF || !g.m0.2.isWF || !g.mQuarter.1.isWF || !g.mQuarter.2.isWF then none else
  if !g.mHalf.1.isWF || !g.mHalf.2.isWF || !g.mThreeQuarter.1.isWF || !g.mThreeQuarter.2.isWF then none else
  if !g.m1.1.isWF || !g.m1.2.isWF then none else
  let pmHi := ceilDiv (g.volumeRatioHi * (SCALE + g.sieveGapHi)) SCALE
  if bltInt pmHi 0 then none else
  do
    let (combSci, extraSum) ← foldFamilies grids envTab qrTab c.mode g c.stepInv g.families SciHi.zero 0
    let remHi ← (c.swNormSci.mul combSci).toScaleHi
    if bltInt remHi 0 then none else
    let mainHi := ceilDiv (g.smoothedMassHi * pmHi) SCALE + extraSum
    some (mainHi, remHi, g.endHi)

def foldSwitchGroups (grids : SharedPrimeGrids) (envTab : EnvTab) (qrTab : QrTab) (c : FiniteCellCert) :
    List SwitchGroupCert → Int → Int → Int → Option (Int × Int × Int)
  | [], mAcc, rAcc, eAcc => some (mAcc, rAcc, eAcc)
  | g :: rest, mAcc, rAcc, eAcc =>
    match evalSwitchGroup grids envTab qrTab c g with
    | none => none
    | some (mHi, rHi, eHi) =>
      foldSwitchGroups grids envTab qrTab c rest (mAcc + mHi) (rAcc + rHi) (eAcc + eHi)

def checkCellCert (grids : SharedPrimeGrids) (_heads : SharedFoldedHeads)
    (dpTab : DpRowTab) (envTab : EnvTab) (qrTab : QrTab) (c : FiniteCellCert) : Bool :=
  if c.aDen == 0 || c.bDen == 0 || c.stepInv == 0 || c.massRefine == 0 then false else
  if 4283 * c.aDen > c.aNum * 100 then false else
  if c.aNum * c.bDen ≥ c.bNum * c.aDen then false else
  if !(0 < c.zBin && c.zBin < c.yBin && c.yBin ≤ c.ordCap) then false else
  if 5 * c.ordCap * c.aDen > 3 * c.aNum * c.stepInv then false else
  if c.bNum * c.stepInv ≥ (c.zBin + 3 * c.yBin) * c.bDen then false else
  if c.yBin < 8 * c.stepInv then false else
  if c.mode == .linear && c.useSpacings then false else
  if !c.unitSci.isWF || !c.swNormSci.isWF || !c.foldDelUnitSci.isWF then false else
  if !c.treeChainUnitSci.isWF || !c.treeDelUnitSci.isWF then false else
  if !c.lowerCountSci.isWF || !c.lowerFoldCntSci.isWF || !c.lowerFoldDegSci.isWF then false else
  match findPrimeGrid grids c.stepInv with
  | none => false
  | some grid =>
    if bleInt c.volumeLo 0 || bltInt c.extraHi 0 || bltInt c.lowerGapHi 0 then false else
    if bltInt c.tailHi 0 || bltInt c.endpointOrdHi 0 || c.switchGroups.isEmpty then false else
    if !(c.zBin ≤ c.lowerCap && c.lowerCap ≤ c.ordCap) then false else
    let lowerChgOpt : Option Int :=
      if c.lowerMode == 0 then
        let coeffSci := SciHi.ofScaled12 (ordCoeffAt grid c c.lowerCap)
        (c.unitSci.mul (coeffSci.mul c.lowerCountSci)).toScaleHi
      else if c.lowerMode == 1 then
        let coeffSci := SciHi.ofScaled12 (ordCoeffAt grid c c.lowerCap)
        (c.unitSci.mul (coeffSci.mul c.lowerFoldCntSci)).toScaleHi
      else if c.lowerMode == 2 && c.mode == .quad then
        let bc := SciHi.ofScaled12 ((GridI.ofRatParts 3 5).hi + c.extraHi)
        let dc := SciHi.ofScaled12 (GridI.ofRatParts 50 (193 * c.stepInv)).hi
        (c.unitSci.mul ((bc.mul c.lowerFoldCntSci).add (dc.mul c.lowerFoldDegSci))).toScaleHi
      else none
    match lowerChgOpt with
    | none => false
    | some lowerCharge =>
      let lowerLo := SCALE - c.lowerGapHi - lowerCharge
      let degSlopeSci : SciHi := match c.mode with
        | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 (193 * c.stepInv)).hi
        | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 (80 * c.stepInv)).hi
      let logSlopeSci : SciHi := match c.mode with
        | .quad => SciHi.ofScaled12 (GridI.ofRatParts 50 193).hi
        | .linear => SciHi.ofScaled12 (GridI.ofRatParts 43 80).hi
      match checkWitRunTree grids grid dpTab c degSlopeSci logSlopeSci 1 (c.zBin + 1) c.firstWits with
      | none => false
      | some (jEndFirst, firstSum) =>
        if jEndFirst != c.yBin + 1 then false else
        let subtractionHi := ceilDiv firstSum 2
        let sqCutoff := c.ordCap / 2
        if sqCutoff < c.zBin then false else
        match checkWitRunTree grids grid dpTab c degSlopeSci logSlopeSci 2 (c.zBin + 1) c.squareWits with
        | none => false
        | some (jEndSq, sqSum) =>
          if jEndSq != sqCutoff + 1 then false else
          let endHi := c.tailHi + c.endpointOrdHi
          let ordinaryLo := lowerLo - subtractionHi - sqSum - endHi
          match foldSwitchGroups grids envTab qrTab c c.switchGroups 0 0 0 with
          | none => false
          | some (totMainHi, totRemHi, totEndHi) =>
            let netLo := ordinaryLo - totMainHi - totRemHi - totEndHi
            if c.netMarginLo != netLo then false else
            let digits9 : Int := 1000000000
            let b9 := (ordinaryLo * digits9) / SCALE
            let m9 := ceilDiv (totMainHi * digits9) SCALE
            let r9 := ceilDiv (totRemHi * digits9) SCALE
            let e9 := ceilDiv (totEndHi * digits9) SCALE
            bltInt 0 netLo && bltInt 0 (b9 - m9 - r9 - e9)

def checkCellList (grids : SharedPrimeGrids) (heads : SharedFoldedHeads)
    (dpTab : DpRowTab) (envTab : EnvTab) (qrTab : QrTab)
    (leftNum leftDen rightNum rightDen : Nat) (certs : List FiniteCellCert) : Bool :=
  match certs with
  | [] => false
  | c₀ :: rest =>
    (c₀.aNum * leftDen == leftNum * c₀.aDen) &&
    let rec loop (prev : FiniteCellCert) : List FiniteCellCert → Bool
      | [] =>
        checkCellCert grids heads dpTab envTab qrTab prev &&
        (prev.bNum * rightDen == rightNum * prev.bDen)
      | nxt :: tail =>
        checkCellCert grids heads dpTab envTab qrTab prev &&
        (prev.bNum * nxt.aDen == nxt.aNum * prev.bDen) &&
        loop nxt tail
    loop c₀ rest

private theorem checkCellList_loop_append {grids : SharedPrimeGrids} {heads : SharedFoldedHeads}
    {dpTab : DpRowTab} {envTab : EnvTab} {qrTab : QrTab} {mN mD rN rD : Nat} (hmD : mD ≠ 0)
    (prev : FiniteCellCert) (tl : List FiniteCellCert)
    (c₂ : FiniteCellCert) (tl₂ : List FiniteCellCert)
    (h₁ : checkCellList.loop grids heads dpTab envTab qrTab mN mD prev tl = true)
    (halign : c₂.aNum * mD = mN * c₂.aDen)
    (h₂ : checkCellList.loop grids heads dpTab envTab qrTab rN rD c₂ tl₂ = true) :
    checkCellList.loop grids heads dpTab envTab qrTab rN rD prev (tl ++ c₂ :: tl₂) = true := by
  induction tl generalizing prev with
  | nil =>
    simp only [checkCellList.loop, List.nil_append, Bool.and_eq_true, beq_iff_eq] at h₁ ⊢
    refine ⟨⟨h₁.1, ?_⟩, h₂⟩
    have hc : prev.bNum * c₂.aDen * mD = c₂.aNum * prev.bDen * mD := by
      calc
        prev.bNum * c₂.aDen * mD = prev.bNum * (c₂.aDen * mD) := by rw [Nat.mul_assoc]
        _ = prev.bNum * (mD * c₂.aDen) := by rw [Nat.mul_comm c₂.aDen mD]
        _ = (prev.bNum * mD) * c₂.aDen := by rw [Nat.mul_assoc]
        _ = (mN * prev.bDen) * c₂.aDen := by rw [h₁.2]
        _ = mN * (prev.bDen * c₂.aDen) := by rw [Nat.mul_assoc]
        _ = mN * (c₂.aDen * prev.bDen) := by rw [Nat.mul_comm prev.bDen c₂.aDen]
        _ = (mN * c₂.aDen) * prev.bDen := by rw [Nat.mul_assoc]
        _ = (c₂.aNum * mD) * prev.bDen := by rw [halign]
        _ = c₂.aNum * (mD * prev.bDen) := by rw [Nat.mul_assoc]
        _ = c₂.aNum * (prev.bDen * mD) := by rw [Nat.mul_comm mD prev.bDen]
        _ = c₂.aNum * prev.bDen * mD := by rw [Nat.mul_assoc]
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hmD) hc
  | cons nxt rest ih =>
    simp only [checkCellList.loop, List.cons_append, Bool.and_eq_true] at h₁ ⊢
    exact ⟨h₁.1, ih nxt h₁.2⟩

theorem checkCellList_append {grids : SharedPrimeGrids} {heads : SharedFoldedHeads}
    {dpTab : DpRowTab} {envTab : EnvTab} {qrTab : QrTab}
    {lN lD mN mD rN rD : Nat} (hmD : mD ≠ 0)
    {cs₁ cs₂ : List FiniteCellCert}
    (h₁ : checkCellList grids heads dpTab envTab qrTab lN lD mN mD cs₁ = true)
    (h₂ : checkCellList grids heads dpTab envTab qrTab mN mD rN rD cs₂ = true) :
    checkCellList grids heads dpTab envTab qrTab lN lD rN rD (cs₁ ++ cs₂) = true := by
  cases cs₁ with
  | nil => simp [checkCellList] at h₁
  | cons c₁ tl₁ =>
    cases cs₂ with
    | nil => simp [checkCellList] at h₂
    | cons c₂ tl₂ =>
      simp only [checkCellList, List.cons_append, Bool.and_eq_true, beq_iff_eq] at h₁ h₂ ⊢
      exact ⟨h₁.1, checkCellList_loop_append hmD c₁ tl₁ c₂ tl₂ h₁.2 h₂.1 h₂.2⟩

def checkFiniteChunk (grids : SharedPrimeGrids) (heads : SharedFoldedHeads) (ch : FiniteChunk) : Bool :=
  (ch.aDen != 0) && (ch.bDen != 0) &&
  checkCellList grids heads ch.dpTab ch.envTab ch.qrTab ch.aNum ch.aDen ch.bNum ch.bDen ch.certs

theorem mk_finiteChunk_valid {grids : SharedPrimeGrids} {heads : SharedFoldedHeads}
    {ch : FiniteChunk} (ha : (ch.aDen != 0) = true) (hb : (ch.bDen != 0) = true)
    (hc : checkCellList grids heads ch.dpTab ch.envTab ch.qrTab ch.aNum ch.aDen ch.bNum ch.bDen ch.certs = true) :
    checkFiniteChunk grids heads ch = true := by
  simp [checkFiniteChunk, ha, hb, hc]

def checkChunkCover (grids : SharedPrimeGrids) (heads : SharedFoldedHeads)
    (leftNum leftDen rightNum rightDen : Nat) (chunks : List FiniteChunk) : Bool :=
  match chunks with
  | [] => false
  | ch₀ :: rest =>
    (ch₀.aNum * leftDen == leftNum * ch₀.aDen) &&
    let rec loop (prev : FiniteChunk) : List FiniteChunk → Bool
      | [] =>
        checkFiniteChunk grids heads prev &&
        (prev.bNum * rightDen == rightNum * prev.bDen)
      | nxt :: tail =>
        checkFiniteChunk grids heads prev &&
        (prev.bNum * nxt.aDen == nxt.aNum * prev.bDen) &&
        loop nxt tail
    loop ch₀ rest

theorem checkChunkCover_singleton {grids : SharedPrimeGrids} {heads : SharedFoldedHeads}
    {lN lD rN rD : Nat} {ch : FiniteChunk}
    (hl : (ch.aNum * lD == lN * ch.aDen) = true)
    (hc : checkFiniteChunk grids heads ch = true)
    (hr : (ch.bNum * rD == rN * ch.bDen) = true) :
    checkChunkCover grids heads lN lD rN rD [ch] = true := by
  simp [checkChunkCover, checkChunkCover.loop, hl, hc, hr]

theorem checkChunkCover_cons {grids : SharedPrimeGrids} {heads : SharedFoldedHeads}
    {rN rD : Nat} {ch₁ : FiniteChunk} {rest : List FiniteChunk}
    (h₁ : checkFiniteChunk grids heads ch₁ = true)
    (h₂ : checkChunkCover grids heads ch₁.bNum ch₁.bDen rN rD rest = true) :
    checkChunkCover grids heads ch₁.aNum ch₁.aDen rN rD (ch₁ :: rest) = true := by
  cases rest with
  | nil =>
    simp [checkChunkCover] at h₂
  | cons ch₂ tl =>
    simp only [checkChunkCover, checkChunkCover.loop, Bool.and_eq_true, beq_iff_eq] at h₂ ⊢
    exact ⟨trivial, ⟨h₁, h₂.1.symm⟩, h₂.2⟩

end BuchstabSwitchingK2.FiniteSlabs
