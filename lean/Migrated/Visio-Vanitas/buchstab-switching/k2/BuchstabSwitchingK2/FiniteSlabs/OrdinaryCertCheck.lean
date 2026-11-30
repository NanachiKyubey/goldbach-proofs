import BuchstabSwitchingK2.FiniteSlabs.CertTypes

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Pure-Init Self-Verifying Checkers for Ordinary Finite-Slab Witnesses (`OrdinaryCertCheck.lean`)

Zero-Mathlib (`Init` + `CertTypes` only) executable checkers designed for fast `decide +kernel`
verification (`0` `native_decide`, `0` `Float`, `0` `sorry`, `0` custom axioms) of EVERY
precomputed ordinary-side witness in `SharedData`, `SharedDataExt`, `TreeCerts`, and `Chunk01..18`:

1. **Exact Outward Exponential & High-Precision `SciHi18` Arithmetic**:
   - `expPosLo20 (num den : Nat) : Int × Int` computing a certified lower bound
     `m * 10^e ≤ exp(num / den)` via dyadic halving + 20-term Taylor sum at `10^22` precision.
   - `checkRatExpNegLeSci`, `checkRatExpNegLeScale`, `checkBetaZeroBound`, `checkQPrimBase`.
2. **Stopping-Tree Exact Metadata Checker (`checkTreeMetaEntry`, `checkTreeMetaTab`)**:
   - Verifies EVERY field of `TreeMetaEntry` (`numPrimes`, `wCap`, `gapHi`, `absMass`, `logAbs`,
     `primMass`, `logPrim`) directly from `OddStoppingTree` at `10^18` internal scale using
     exact odd primes `3 .. 241` and a pure functional radix-trie conductor accumulator.
3. **Linear-Pass `RosserBinDP` & `FoldedHead` Checkers (`checkDpTabForCfg`)**:
   - Pure `O(cap)` list-based DP recurrences (`addGapBin18`, `addCountBin18`, `addWeightedBin18`)
     with ZERO `Array.set!` quadratic overhead in the Lean kernel.
   - Fast `O(d * 2^d)` exact `sigma = 0` folded-head profile evaluator (`evalHeadProfileAt`) and
     verification of every `.plain` and `.folded` `OrdDpRow` per `(stepInv, zBin, ordFoldPrime, mode)`.
4. **Cell Ordinary Scalar & Pruned-Row Checkers (`checkCellOrdScalars`, `checkCellPrunedRows`)**:
   - Verifies `volumeLo`, `unitSci`, `foldDelUnitSci`, `treeChainUnitSci`, `treeDelUnitSci`,
     `extraHi`, `tailHi`, `endpointOrdHi`, `lowerGapHi`, `lowerCountSci`, `lowerFoldCntSci`,
     `lowerFoldDegSci`, and every `.pruned` witness row occurrence (`tm.numPrimes`, `totNoExtraHi`).

All mathematical soundness theorems (`check* = true → ...` in `ℝ` and `Finset ℕ`) are proved in
`OrdinaryCertAudit.lean`.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

/-! ## Section 1: 18-Digit Outward Arithmetic & Certified Exponential Lower Bound -/

/-- Internal high-precision scale `10^18` (eliminating multi-step rounding drift vs `SCALE = 10^10`). -/
def OrdS18 : Int := 1000000000000000000

/-- Exact 28-digit gap/survival scale `10^28` (`= SCALE * OrdS18`, eliminating drift across 348-bin DP). -/
def S28 : Int := 10000000000000000000000000000

/-- Mantissa ceiling `10^19` for normalized `SciHi18`. -/
def SCI18_HI : Int := 10000000000000000000

/-- Rescaling factor `OrdS18 / SCALE = 10^8`. -/
def S18_TO_10 : Int := 100000000

/-- Taylor internal precision `10^22` for `expPosLo20`. -/
def EXP_PREC : Int := 10000000000000000000000

/-- Re-normalization cap `10^23` during squarings in `expPosLo20`. -/
def EXP_NORM_HI : Int := 100000000000000000000000

/-- Compute `10 ^ n` on `Int` via fast binary exponentiation. -/
def pow10Int (n : Nat) : Int :=
  let rec go (fuel : Nat) (base acc : Int) (e : Nat) : Int :=
    match fuel with
    | 0 => acc
    | f + 1 =>
      if e == 0 then acc
      else if e % 2 == 1 then go f (base * base) (acc * base) (e / 2)
      else go f (base * base) acc (e / 2)
  go (n + 1) 10 1 n

/-- Normalized 18-digit upper bound `mant * 10 ^ exp10` (`0 ≤ mant`, zero `Float`). -/
structure SciHi18 where
  mant  : Int
  exp10 : Int
  deriving DecidableEq, Repr, Inhabited

namespace SciHi18

def zero : SciHi18 := ⟨0, 0⟩

def one : SciHi18 := ⟨OrdS18, -18⟩

def upLoop : Nat → Int → Int → SciHi18
  | 0, m, e => ⟨m, e⟩
  | f + 1, m, e =>
    if bltInt m OrdS18 then upLoop f (m * 10) (e - 1) else ⟨m, e⟩

def downLoop : Nat → Int → Int → SciHi18
  | 0, m, e => ⟨m, e⟩
  | f + 1, m, e =>
    if bleInt SCI18_HI m then downLoop f (ceilDiv m 10) (e + 1) else ⟨m, e⟩

/-- Normalize `(m, e)` into `[10^18, 10^19)` with conservative outward ceiling. -/
def normPos (m e : Int) : SciHi18 :=
  if bleInt m 0 then zero
  else if bltInt m OrdS18 then upLoop 64 m e
  else if bleInt SCI18_HI m then downLoop 400 m e
  else ⟨m, e⟩

def ofNat (n : Nat) : SciHi18 := normPos n 0

def ofS18 (v : Int) : SciHi18 := normPos v (-18)

def ofSciHi (a : SciHi) : SciHi18 := normPos a.mant a.exp10

def mul (a b : SciHi18) : SciHi18 :=
  if a.mant == 0 || b.mant == 0 then zero
  else
    let prod := a.mant * b.mant
    if bleInt SCI18_HI prod then
      normPos (ceilDiv prod OrdS18) (a.exp10 + b.exp10 + 18)
    else
      normPos prod (a.exp10 + b.exp10)

def mulNat (c : Nat) (a : SciHi18) : SciHi18 :=
  if c == 0 || a.mant == 0 then zero
  else normPos ((c : Int) * a.mant) a.exp10

def divNatCeil (a : SciHi18) (d : Nat) : SciHi18 :=
  if a.mant == 0 || d == 0 then zero
  else normPos (ceilDiv a.mant d) a.exp10

def POW10_21 : Int := 1000000000000000000000
def POW10_40 : Int := 10000000000000000000000000000000000000000
def POW10_60 : Int := 1000000000000000000000000000000000000000000000000000000000000

def addOrdered (am ae bm be : Int) : SciHi18 :=
  let diff := ae - be
  if bleInt 21 diff && bleInt bm POW10_21 then
    normPos (am + 1) ae
  else
    let p := pow10Int diff.toNat
    normPos (am + ceilDiv bm p) ae

def add (a b : SciHi18) : SciHi18 :=
  if a.mant == 0 then b
  else if b.mant == 0 then a
  else if bleInt b.exp10 a.exp10 then addOrdered a.mant a.exp10 b.mant b.exp10
  else addOrdered b.mant b.exp10 a.mant a.exp10

/-- Exact outward comparison `a.val ≤ b.val` against a `CertTypes.SciHi` (`10^10`-normalized). -/
def leSciHi (a : SciHi18) (b : SciHi) : Bool :=
  if bleInt a.mant 0 then bleInt 0 b.mant
  else if bleInt b.mant 0 then false
  else
    if bleInt a.exp10 b.exp10 then
      let sh := (b.exp10 - a.exp10).toNat
      if sh > 40 then bleInt a.mant POW10_40
      else bleInt a.mant (b.mant * pow10Int sh)
    else
      let sh := (a.exp10 - b.exp10).toNat
      if sh > 40 then false
      else bleInt (a.mant * pow10Int sh) b.mant

end SciHi18

/-- Exact comparison `(v : ℝ) / 10^18 ≤ b.val` for nonnegative `v : Int` and `b : SciHi`. -/
def leS18SciHi (v : Int) (b : SciHi) : Bool :=
  if bleInt v 0 then bleInt 0 b.mant
  else if bleInt b.mant 0 then false
  else
    let sh := b.exp10 + 18
    if bleInt 0 sh then
      if bleInt 40 sh then bleInt v SciHi18.POW10_40
      else bleInt v (b.mant * pow10Int sh.toNat)
    else
      let negSh := (-sh).toNat
      if negSh > 40 then false
      else bleInt (v * pow10Int negSh) b.mant

/-- Find minimal `k ≤ fuel` with `num * 8 ≤ den * 2^k`. -/
def expHalvingsLoop : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, k => k
  | f + 1, num, den, pow2, k =>
    if num * 8 ≤ den * pow2 then k
    else expHalvingsLoop f num den (pow2 * 2) (k + 1)

/-- Floor Taylor sum `∑_{j=0}^{terms} ⌊EXP_PREC * (num / d)^j / j!⌋` (`≤ EXP_PREC * exp(num/d)`). -/
def expTaylorLoLoop : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, _, _, acc => acc
  | f + 1, num, d, j, tNum, tDen, acc =>
    let nNum := tNum * num
    let nDen := tDen * (d * j)
    let term := nNum / nDen
    expTaylorLoLoop f num d (j + 1) nNum nDen (acc + term)

/-- Floor normalization downward: divides `m` by `10` (rounding DOWN!) while `m ≥ EXP_NORM_HI`. -/
def expDownFloorLoop : Nat → Int → Int → Int × Int
  | 0, m, e => (m, e)
  | f + 1, m, e =>
    if bleInt EXP_NORM_HI m then expDownFloorLoop f (m / 10) (e + 1) else (m, e)

/-- Repeated floor-squaring `k` times maintaining `m * 10^e ≤ (m₀ * 10^e₀)^(2^k)`. -/
def expSquareLoLoop : Nat → Int → Int → Int × Int
  | 0, m, e => (m, e)
  | k + 1, m, e =>
    let m1 := (m * m) / EXP_PREC
    let e1 := 2 * e + 22
    let ⟨m2, e2⟩ := expDownFloorLoop 40 m1 e1
    expSquareLoLoop k m2 e2

/-- Certified lower bound `(m, e)` with `0 < m` and `m * 10^e ≤ Real.exp (num / den)`
    (valid for all `den > 0`, accurate to ~20 decimal digits for `num / den ≤ 4000`). -/
def expPosLo20 (num den : Nat) : Int × Int :=
  if den == 0 then (0, 0)
  else if num == 0 then (EXP_PREC, -22)
  else
    let k := expHalvingsLoop 24 num den 1 0
    let d := den * (Nat.pow 2 k)
    let pNat : Nat := EXP_PREC.toNat
    let tSum : Nat := expTaylorLoLoop 19 num d 1 pNat 1 pNat
    expSquareLoLoop k (tSum : Int) (-22)

/-- Exact outward verification of `(rNum / rDen) * exp(-eNum / eDen) ≤ target.val`
    via single-rounding cross-multiplication against `expPosLo20 eNum eDen`. -/
def checkRatExpNegLeSci (rNum rDen eNum eDen : Nat) (target : SciHi) : Bool :=
  if rNum == 0 then bleInt 0 target.mant
  else if rDen == 0 || eDen == 0 || bleInt target.mant 0 then false
  else
    let ⟨m, e⟩ := expPosLo20 eNum eDen
    if bleInt m 0 then false
    else
      let sh := target.exp10 + e
      let lhsBase : Int := rNum
      let rhsBase : Int := target.mant * (rDen : Int) * m
      if bleInt 0 sh then
        if bleInt 60 sh then bleInt lhsBase SciHi18.POW10_60
        else bleInt lhsBase (rhsBase * pow10Int sh.toNat)
      else
        let negSh := (-sh).toNat
        if negSh > 60 then false
        else bleInt (lhsBase * pow10Int negSh) rhsBase

/-- Exact outward verification of `(rNum / rDen) * exp(-eNum / eDen) ≤ targetHi / SCALE`. -/
def checkRatExpNegLeScale (rNum rDen eNum eDen : Nat) (targetHi : Int) : Bool :=
  checkRatExpNegLeSci rNum rDen eNum eDen ⟨targetHi, -10⟩

/-- Exact outward verification of `(rNum / rDen) * (1 / (exp(eNum / eDen) - 1)) ≤ targetHi / SCALE`
    for `exp(eNum / eDen) > 1` (used for unsieved square tail `t ≥ 13`). -/
def checkRatInvExpSubOneLeScale (rNum rDen eNum eDen : Nat) (targetHi : Int) : Bool :=
  if rNum == 0 then bleInt 0 targetHi
  else if rDen == 0 || eDen == 0 || bleInt targetHi 0 then false
  else
    let ⟨m, e⟩ := expPosLo20 eNum eDen
    if bleInt m 0 then false
    else
      let dLo : Int :=
        if bleInt 0 e then m - 1
        else
          let negE := (-e).toNat
          if negE > 25 then 0
          else m - pow10Int negE
      if bleInt dLo 0 then false
      else
        let sh := e - 10
        let lhsBase : Int := rNum
        let rhsBase : Int := targetHi * (rDen : Int) * dLo
        if bleInt 0 sh then
          if bleInt 60 sh then bleInt lhsBase SciHi18.POW10_60
          else bleInt lhsBase (rhsBase * pow10Int sh.toNat)
        else
          let negSh := (-sh).toNat
          if negSh > 60 then false
          else bleInt (lhsBase * pow10Int negSh) rhsBase

/-- Exact outward verification of `betaZeroBoundReal (logNum / logDen) (minNum / minDen) ≤ valHi / SCALE`:
    `max (3/5) ((50/193) * (logNum/logDen) - 115/386 + (3/5) * exp(-minNum / (2 * minDen))) ≤ valHi / SCALE`. -/
def checkBetaZeroBound (logNum logDen minNum minDen : Nat) (valHi : Int) : Bool :=
  if logDen == 0 || minDen == 0 then false
  else if !bleInt (3 * SCALE) (5 * valHi) then false
  else
    let diffNum : Int :=
      386 * (logDen : Int) * valHi - (100 * (logNum : Int) - 115 * (logDen : Int)) * SCALE
    if bleInt diffNum 0 then false
    else
      let ⟨m, e⟩ := expPosLo20 minNum (2 * minDen)
      if bleInt m 0 then false
      else
        let lhs : Int := 1158 * (logDen : Int) * SCALE
        let rhs : Int := 5 * diffNum * m
        if bleInt 0 e then
          if bleInt 60 e then bleInt lhs SciHi18.POW10_60
          else bleInt lhs (rhs * pow10Int e.toNat)
        else
          let negE := (-e).toNat
          if negE > 60 then false
          else bleInt (lhs * pow10Int negE) rhs

/-- Exact outward verification of `qPrimBaseReal pPower ((j-1)/stepInv) (j/stepInv) ≤ valHi / SCALE`
    for `j ≥ 2`, `pPower ∈ {1, 2}`:
    `max 0 ((50/193)*(pPower*j/stepInv) - 1/16 + (3/5)*exp(-pPower*(j-1)/stepInv)/(1 - exp(-(j-1)/stepInv))) ≤ valHi / SCALE`. -/
def checkQPrimBase (pPower j stepInv : Nat) (valHi : Int) : Bool :=
  if stepInv == 0 || j < 2 || bltInt valHi 0 then false
  else
    let diffNum : Int :=
      3088 * (stepInv : Int) * valHi - (800 * (pPower * j : Int) - 193 * (stepInv : Int)) * SCALE
    if bleInt diffNum 0 then false
    else
      let lo := j - 1
      let ⟨m, e⟩ := expPosLo20 lo stepInv
      if bleInt m 0 then false
      else
        let dLo : Int :=
          if bleInt 0 e then m - 1
          else
            let negE := (-e).toNat
            if negE > 25 then 0
            else m - pow10Int negE
        if bleInt dLo 0 then false
        else if pPower == 1 then
          let lhs : Int := 9264 * (stepInv : Int) * SCALE
          let rhs : Int := 5 * diffNum * dLo
          if bleInt 0 e then
            if bleInt 60 e then bleInt lhs SciHi18.POW10_60
            else bleInt lhs (rhs * pow10Int e.toNat)
          else
            let negE := (-e).toNat
            if negE > 60 then false
            else bleInt (lhs * pow10Int negE) rhs
        else
          let lhs : Int := 9264 * (stepInv : Int) * SCALE
          let rhs : Int := 5 * diffNum * m * dLo
          let e2 := 2 * e
          if bleInt 0 e2 then
            if bleInt 60 e2 then bleInt lhs SciHi18.POW10_60
            else bleInt lhs (rhs * pow10Int e2.toNat)
          else
            let negE := (-e2).toNat
            if negE > 60 then false
            else bleInt (lhs * pow10Int negE) rhs

/-! ## Section 2: Stopping-Tree Exact Metadata Checker (`1,556` `TreeMetaEntry`s) -/

/-- The first 52 odd primes `p_0 = 3, ..., p_51 = 241` covering every pruned stopping tree (`z ≤ 6`). -/
def oddPrimes52 : List Nat :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59,
   61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137,
   139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227,
   229, 233, 239, 241]

/-- Certified `10^18`-scaled upper bounds `⌈log(p_i) * 10^18⌉` for `oddPrimes52`.
    Each entry is verified by `checkLogOddPrimes52 = true` via `expPosLo20` (`Real.log p_i ≤ hi / 10^18`). -/
def logOddPrimes52Hi18 : List Int :=
  [1098612288668109692, 1609437912434100375, 1945910149055313306, 2397895272798370545,
   2564949357461536737, 2833213344056216081, 2944438979166440461, 3135494215929149691,
   3367295829986474028, 3433987204485146246, 3610917912644224445, 3713572066704307804,
   3761200115693562424, 3850147601710058587, 3970291913552121835, 4077537443905719451,
   4110873864173311249, 4204692619390966060, 4262679877041315422, 4290459441148391130,
   4369447852467021495, 4418840607796597924, 4488636369732139839, 4574710978503382823,
   4615120516841259451, 4634728988229635771, 4672828834461906174, 4691347882229143701,
   4727387818712340569, 4844187086458591274, 4875197323201151545, 4919980925828124916,
   4934473933130691758, 5003946305945459142, 5017279836814924329, 5056245805348308058,
   5093750200806762335, 5117993812416755108, 5153291594497778947, 5187385805840754997,
   5198497031265825747, 5252273428046629873, 5262690188904885552, 5283203728737988507,
   5293304824724492396, 5351858133476066496, 5407171771460118759, 5424950017481402676,
   5433722003554239649, 5451038453565700566, 5476463551931510667, 5484796933490654996]

/-- Verify `exp(hi / 10^18) ≥ p` for every `(p, hi)` pair in `oddPrimes52` & `logOddPrimes52Hi18`. -/
def checkLogOddPrimes52Aux : List Nat → List Int → Bool
  | [], [] => true
  | p :: ps, hi :: his =>
    if bleInt hi 0 then false
    else
      let ⟨m, e⟩ := expPosLo20 hi.toNat OrdS18.toNat
      let ok :=
        if bleInt 0 e then bleInt (p : Int) (m * pow10Int e.toNat)
        else
          let negE := (-e).toNat
          if negE > 30 then false
          else bleInt ((p : Int) * pow10Int negE) m
      ok && checkLogOddPrimes52Aux ps his
  | _, _ => false

def checkLogOddPrimes52 : Bool :=
  checkLogOddPrimes52Aux oddPrimes52 logOddPrimes52Hi18

/-- Kernel-verified proof that all 52 entries of `logOddPrimes52Hi18` satisfy `p_i ≤ expPosLo20(hi_i / 10^18)`. -/
theorem checkLogOddPrimes52_ok : checkLogOddPrimes52 = true := by decide +kernel

/-- Exact `stop_j = ⌈OrdS18 / ((p_j - 1) * ∏_{k=j}^{m-1} (p_k - 2)/(p_k - 1))⌉` for `j = 0 .. m - 1`. -/
def computeTreeStops18 (m : Nat) : List Int :=
  let ps := (oddPrimes52.take m).reverse
  let rec go : List Nat → Nat → Nat → List Int → List Int
    | [], _, _, acc => acc
    | p :: rest, sufNum, sufDen, acc =>
      let nNum := sufNum * (p - 2)
      let nDen := sufDen * (p - 1)
      let stopHi := ceilDiv (OrdS18 * (nDen : Int)) (((p - 1) * nNum : Nat) : Int)
      go rest nNum nDen (stopHi :: acc)
  go ps 1 1 []

/-- Local rejected-gap sum `∑_{j < limitIdx, j ∉ accIdxs} ceilDiv (stops[j]) phi`. -/
def sumRejStops (accIdxs : List Nat) (limitIdx phi : Nat) : Nat → List Int → Int → Int
  | _, [], acc => acc
  | j, s :: ss, acc =>
    if j ≥ limitIdx then acc
    else
      let acc' := if accIdxs.contains j then acc else acc + ceilDiv s (phi : Int)
      sumRejStops accIdxs limitIdx phi (j + 1) ss acc'

-- Pure-Init exact `10^18`-scaled upper bound on `normalizedTreeGap` for an `OddStoppingTree`.
mutual
def treeGap18 (stops : List Int) (limitIdx phi : Nat) : OddStoppingTree → Int
  | .evenNode accepted =>
    let loc := sumRejStops (accepted.map Prod.fst) limitIdx phi 0 stops 0
    loc + treeGapAcc18 stops phi accepted

def treeGapAcc18 (stops : List Int) (phi : Nat) : List (Nat × List OddStoppingTree) → Int
  | [] => 0
  | (j, subs) :: rest =>
    let pj := oddPrimes52.getD j 3
    let phi1 := phi * (pj - 1)
    treeGapSubs18 stops phi1 0 subs + treeGapAcc18 stops phi rest

def treeGapSubs18 (stops : List Int) (phi k : Nat) : List OddStoppingTree → Int
  | [] => 0
  | sub :: rest =>
    let pk := oddPrimes52.getD k 3
    treeGap18 stops k (phi * (pk - 1)) sub + treeGapSubs18 stops phi (k + 1) rest
end

/-- Pure functional binary trie keyed by squarefree prime-index bitmask `mask : Nat`
    storing `(signedVal18, logHi18, phi, prim)` for `O(depth)` conductor aggregation in kernel! -/
inductive CondTrie : Type where
  | empty
  | node (present : Bool) (val logHi : Int) (phi prim : Nat) (bit0 bit1 : CondTrie)
  deriving Repr, Inhabited

namespace CondTrie

def addTerm : Nat → Nat → Int → Int → Nat → Nat → CondTrie → CondTrie
  | 0, _, v, lg, ph, pr, .empty =>
    .node true v lg ph pr .empty .empty
  | 0, _, v, lg, ph, pr, .node pres oldV oldLg oldPh oldPr b0 b1 =>
    if pres then .node true (oldV + v) oldLg oldPh oldPr b0 b1
    else .node true v lg ph pr b0 b1
  | fuel + 1, mask, v, lg, ph, pr, t =>
    if mask == 0 then
      match t with
      | .empty => .node true v lg ph pr .empty .empty
      | .node pres oldV oldLg oldPh oldPr b0 b1 =>
        if pres then .node true (oldV + v) oldLg oldPh oldPr b0 b1
        else .node true v lg ph pr b0 b1
    else
      let bit := mask % 2
      let nextM := mask / 2
      match t with
      | .empty =>
        if bit == 0 then
          .node false 0 0 1 1 (addTerm fuel nextM v lg ph pr .empty) .empty
        else
          .node false 0 0 1 1 .empty (addTerm fuel nextM v lg ph pr .empty)
      | .node pres oldV oldLg oldPh oldPr b0 b1 =>
        if bit == 0 then
          .node pres oldV oldLg oldPh oldPr (addTerm fuel nextM v lg ph pr b0) b1
        else
          .node pres oldV oldLg oldPh oldPr b0 (addTerm fuel nextM v lg ph pr b1)

/-- Fold all present entries of `CondTrie` into `(absMass18, logAbs18, primMass18, logPrim18)`
    using exact error slack `nodeCount` (`|true_U(f)| * OrdS18 ≤ max (-val) (val + nodeCount)`). -/
def foldMoments (nodeCount : Int) : CondTrie → Int × Int × Int × Int → Int × Int × Int × Int
  | .empty, acc => acc
  | .node pres val logHi phi prim b0 b1, acc =>
    let acc1 :=
      if pres then
        let up := max (-val) (val + nodeCount)
        let w := ceilDiv (up * (prim : Int)) (phi : Int)
        (acc.1 + up,
         acc.2.1 + ceilDiv (up * logHi) OrdS18,
         acc.2.2.1 + w,
         acc.2.2.2 + ceilDiv (w * logHi) OrdS18)
      else acc
    let acc2 := foldMoments nodeCount b0 acc1
    foldMoments nodeCount b1 acc2

end CondTrie

/-- Divisor record `(mask, phi, logHi18, prim)` for a squarefree divisor of a tree node `d`. -/
abbrev DivRec := Nat × Nat × Int × Nat

/-- Emit all divisor contributions of a tree node `d` (with `phi_d` and sign `s ∈ {1, -1}`) into `CondTrie`. -/
def emitDivs (sign : Int) (phiD : Nat) (divs : List DivRec) (tr : CondTrie) : CondTrie :=
  divs.foldl (fun acc ⟨mask, phiF, logF, primF⟩ =>
    let v := (sign * OrdS18 * (phiF : Int)) / (phiD : Int)
    CondTrie.addTerm 54 mask v logF phiF primF acc) tr

/-- Extend a divisor list by multiplying by prime `p_j` (at bit index `j`, prime `p`, log `logP`). -/
def extendDivs (j p : Nat) (logP : Int) (divs : List DivRec) : List DivRec :=
  let bit := Nat.pow 2 j
  let extra := divs.map fun ⟨mask, phiF, logF, primF⟩ =>
    (mask + bit, phiF * (p - 1), logF + logP, primF * (p - 2))
  divs ++ extra

-- Accumulate `(nodeCount, maxLog18, CondTrie)` over all even & odd nodes of `OddStoppingTree`.
mutual
def visitTreeEven (divs : List DivRec) (phiD : Nat) (logD : Int)
    (state : Nat × Int × CondTrie) : OddStoppingTree → Nat × Int × CondTrie
  | .evenNode accepted =>
    let tr1 := emitDivs 1 phiD divs state.2.2
    let st1 := (state.1 + 1, max state.2.1 logD, tr1)
    visitTreeAcc divs phiD logD st1 accepted

def visitTreeAcc (divs : List DivRec) (phiD : Nat) (logD : Int)
    (state : Nat × Int × CondTrie) : List (Nat × List OddStoppingTree) → Nat × Int × CondTrie
  | [] => state
  | (j, subs) :: rest =>
    let pj := oddPrimes52.getD j 3
    let lpj := logOddPrimes52Hi18.getD j 0
    let divsOdd := extendDivs j pj lpj divs
    let phiOdd := phiD * (pj - 1)
    let logOdd := logD + lpj
    let trOdd := emitDivs (-1) phiOdd divsOdd state.2.2
    let stOdd := (state.1 + 1, max state.2.1 logOdd, trOdd)
    let stAfterSubs := visitTreeSubs divsOdd phiOdd logOdd 0 stOdd subs
    visitTreeAcc divs phiD logD stAfterSubs rest

def visitTreeSubs (divsOdd : List DivRec) (phiOdd : Nat) (logOdd : Int) (k : Nat)
    (state : Nat × Int × CondTrie) : List OddStoppingTree → Nat × Int × CondTrie
  | [] => state
  | sub :: rest =>
    let pk := oddPrimes52.getD k 3
    let lpk := logOddPrimes52Hi18.getD k 0
    let divsEven := extendDivs k pk lpk divsOdd
    let phiEven := phiOdd * (pk - 1)
    let logEven := logOdd + lpk
    let st1 := visitTreeEven divsEven phiEven logEven state sub
    visitTreeSubs divsOdd phiOdd logOdd (k + 1) st1 rest
end

/-- Compute `(absMass18, logAbs18, primMass18, logPrim18, maxLog18)` for an `OddStoppingTree`. -/
def computeTreeMoments18 (T : OddStoppingTree) : Int × Int × Int × Int × Int :=
  let ⟨cnt, maxLog, tr⟩ := visitTreeEven [(0, 1, 0, 1)] 1 0 (0, 0, .empty) T
  let ⟨aM, lA, pM, lP⟩ := CondTrie.foldMoments (cnt : Int) tr (0, 0, 0, 0)
  (aM, lA, pM, lP, maxLog)

/-- Fast structural + `gapHi` check (for when conductor moments are checked once per unique `DagNode`). -/
def checkTreeGapOnly (e : TreeCertEntry) (tm : TreeMetaEntry) : Bool :=
  (tm.numPrimes == e.numPrimes) &&
  (tm.wCap == e.wCap) &&
  (Nat.ble e.numPrimes 52) &&
  (Nat.ble 1 e.wCap) &&
  OddStoppingTree.checkWellFormed e.numPrimes e.tree &&
  Nat.ble (OddStoppingTree.treeExactMaxWeight e.numPrimes e.tree) e.wCap &&
  bleInt 0 tm.gapHi &&
  tm.absMass.isWF && tm.logAbs.isWF && tm.primMass.isWF && tm.logPrim.isWF &&
  let stops := computeTreeStops18 e.numPrimes
  let g18 := treeGap18 stops e.numPrimes 1 e.tree
  bleInt (ceilDiv g18 S18_TO_10) tm.gapHi

/-- Complete verification of a single `(TreeCertEntry, TreeMetaEntry)` pair:
    `numPrimes`, `wCap`, `WellFormed`, `treeExactMaxWeight ≤ wCap`, `gapHi`, AND all 4 moments! -/
def checkTreeMetaEntry (e : TreeCertEntry) (tm : TreeMetaEntry) : Bool :=
  checkTreeGapOnly e tm &&
  let ⟨aM, lA, pM, lP, _⟩ := computeTreeMoments18 e.tree
  leS18SciHi aM tm.absMass &&
  leS18SciHi lA tm.logAbs &&
  leS18SciHi pM tm.primMass &&
  leS18SciHi lP tm.logPrim

/-- Verify a slice of `TreeCertEntry`s starting at index `idx` against `TreeMetaTab`. -/
def checkTreeMetaAux (tab : TreeMetaTab) : Nat → List TreeCertEntry → Bool
  | _, [] => true
  | idx, e :: rest =>
    (match tab.get idx with
     | none => false
     | some tm => checkTreeMetaEntry e tm) &&
    checkTreeMetaAux tab (idx + 1) rest

/-- Full `TreeMetaTab` verification entry point (`0` unverified trees!). -/
def checkTreeMetaTab (entries : List TreeCertEntry) (tab : TreeMetaTab) : Bool :=
  checkTreeMetaAux tab 0 entries

theorem checkTreeMetaAux_append {tab : TreeMetaTab} {idx : Nat} {xs ys : List TreeCertEntry}
    (h₁ : checkTreeMetaAux tab idx xs = true)
    (h₂ : checkTreeMetaAux tab (idx + xs.length) ys = true) :
    checkTreeMetaAux tab idx (xs ++ ys) = true := by
  induction xs generalizing idx with
  | nil =>
    simp only [List.nil_append]
    simp only [List.length_nil, Nat.add_zero] at h₂
    exact h₂
  | cons e tl ih =>
    simp only [checkTreeMetaAux, List.cons_append, Bool.and_eq_true] at h₁ ⊢
    refine ⟨h₁.1, ih h₁.2 ?_⟩
    have ha : idx + 1 + tl.length = idx + (tl.length + 1) := by
      rw [Nat.add_assoc, Nat.add_comm 1 tl.length]
    rw [ha]
    exact h₂

/-! ## Section 3: High-Precision Prime-Bin Record & Linear-Pass `RosserBinDP` / `FoldedHead` -/

/-- High-precision (`10^18`) prime-bin enclosure avoiding 10-digit multi-bin rounding drift in DP:
    - `smallPrimes`: exact odd primes `≤ 8192` in `(exp((j-1)/stepInv), exp(j/stepInv)]`
    - `restCountHi`: 18-digit upper bound on # odd primes `> 8192` in the bin
    - `restMassHi`: `10^18`-scaled upper bound on `∑_{p > 8192} 1 / (p - 1)` in the bin
    - `survLo18`: `10^18`-scaled lower bound on `∏_{p in bin} (1 - 1 / (p - 1))`. -/
structure PrimeBin18 where
  smallPrimes : List Nat
  restCountHi : SciHi18
  restMassHi  : Int
  survLo18    : Int
  deriving DecidableEq, Repr, Inhabited

/-- Capacity threshold matching `RosserBinDP.minCapacity`. -/
def minCapOrd (side r cost : Nat) : Nat :=
  if side == 0 then
    (2 * ((r - 1) / 2) + 3) * cost + 1
  else if r == 1 then
    cost
  else
    (2 * ((r - 2) / 2) + 4) * cost + 1

/-- Exact `10^28`-scaled upper bounds on elementary symmetric polynomials `e_0, e_1, ..., e_{rMax}`
    of `{1 / (p - 1) : p in bin}` from `PrimeBin18` (`exact_elementary` convolved with `restMass^r / r!`). -/
def binElemCoeffs18 (b : PrimeBin18) (rMax : Nat) : List Int :=
  let smallStep (cs : List Int) (p : Nat) : List Int :=
    let rec go (prev : Int) : List Int → List Int
      | [] => []
      | c :: rest => (c + ceilDiv prev ((p - 1 : Nat) : Int)) :: go c rest
    match cs with
    | [] => []
    | c0 :: rest => c0 :: go c0 rest
  let nSmall := min b.smallPrimes.length rMax
  let smallInit : List Int := S28 :: List.replicate nSmall 0
  let smallCoeffs := b.smallPrimes.foldl smallStep smallInit
  if bleInt b.restMassHi 0 then smallCoeffs
  else
    let rec buildRest : Nat → Nat → Int → List Int → List Int
      | 0, _, _, acc => acc.reverse
      | rem + 1, r, cur, acc =>
        let nxt := ceilDiv (cur * b.restMassHi) ((r : Int) * S28)
        buildRest rem (r + 1) nxt (nxt :: acc)
    let restCoeffs := buildRest rMax 1 S28 [S28]
    if b.smallPrimes.isEmpty then restCoeffs
    else
      let rec conv : Nat → List Int → List Int
        | 0, acc => acc.reverse
        | rem + 1, acc =>
          let r := rMax - rem
          let rec sumK : Nat → List Int → Int → Int
            | _, [], s => s
            | k, sk :: ss, s =>
              if k > r then s
              else
                let rk := restCoeffs.getD (r - k) 0
                sumK (k + 1) ss (s + ceilDiv (sk * rk) S28)
          conv rem (sumK 0 smallCoeffs 0 :: acc)
      S28 :: conv rMax []

/-- Exact `O(cap)` list-based shift-and-add for `addGapBin18`:
    for `k ∈ [kStart, size)`, adds `ceilDiv (coeffHi * old[k - shift]) S28`;
    for `k ∈ [addFirst, addStop)`, additionally adds `coeffHi`. -/
def updGapRow18 (coeffHi : Int) (kStart shift addFirst addStop : Nat) (cur old : List Int) : List Int :=
  let len := cur.length
  if kStart ≥ len && (addFirst ≥ addStop || addFirst ≥ len) then cur
  else
    let rec go (k : Nat) (curL oldShifted : List Int) : List Int :=
      match curL with
      | [] => []
      | c :: cs =>
        let c1 :=
          if k ≥ addFirst && k < addStop then c + coeffHi else c
        if k ≥ kStart then
          match oldShifted with
          | [] => c1 :: go (k + 1) cs []
          | o :: os => (c1 + ceilDiv (coeffHi * o) S28) :: go (k + 1) cs os
        else
          c1 :: go (k + 1) cs oldShifted
    let oldStart := old.drop (kStart - shift)
    go 0 cur oldStart

/-- Linear-pass `O(cap)` bin gap update at `10^28` scale matching `RosserBinDP.addGapBin`. -/
def addGapBin18 (states : List Int × List Int) (cost : Nat) (coeffsTail : List Int) (survLo28 : Int) :
    List Int × List Int :=
  if cost == 0 || states.1.isEmpty || bleInt survLo28 0 then states
  else
    let rec loopR (r : Nat) (cs : List Int) (cur : List Int × List Int) : List Int × List Int :=
      match cs with
      | [] => cur
      | coeffHi :: rest =>
        if bleInt coeffHi 0 then loopR (r + 1) rest cur
        else
          let sh := r * cost
          let old0 := if r % 2 == 1 then states.2 else states.1
          let old1 := if r % 2 == 1 then states.1 else states.2
          let ks0 := minCapOrd 0 r cost
          let ks1 := minCapOrd 1 r cost
          let stopB := (r + 2) * cost + 1
          let (af0, as0) :=
            if (r - 1) % 2 == 0 then (if r == 1 then 0 else minCapOrd 0 (r - 1) cost, stopB)
            else (0, 0)
          let (af1, as1) :=
            if (r - 1) % 2 == 1 then (if r == 1 then 0 else minCapOrd 1 (r - 1) cost, stopB)
            else (0, 0)
          let r0 := updGapRow18 coeffHi ks0 sh af0 as0 cur.1 old0
          let r1 := updGapRow18 coeffHi ks1 sh af1 as1 cur.2 old1
          loopR (r + 1) rest (r0, r1)
    let raw := loopR 1 coeffsTail states
    (raw.1.map fun v => ceilDiv (v * S28) survLo28,
     raw.2.map fun v => ceilDiv (v * S28) survLo28)

/-- Run the complete `10^18`-scale Rosser gap DP across bins `1 .. zBin` up to capacity `cap`. -/
def runGapDp18 (bins18 : Nat → PrimeBin18) (zBin cap : Nat) : List Int × List Int :=
  let init := (List.replicate (cap + 1) (0 : Int), List.replicate (cap + 1) (0 : Int))
  let rec go : Nat → Nat → List Int × List Int → List Int × List Int
    | 0, _, st => st
    | rem + 1, j, st =>
      let b := bins18 j
      let rMax := cap / j
      if rMax == 0 || (b.smallPrimes.isEmpty && bleInt b.restMassHi 0) then
        go rem (j + 1) st
      else
        let coeffs := binElemCoeffs18 b rMax
        let st' := addGapBin18 st j coeffs.tail b.survLo18
        go rem (j + 1) st'
  go zBin 1 init

/-- Exact binomial coefficients `C(n, r)` (for `n < 10^19`, exact integer `Nat.choose`)
    or upper bound `n^r / r!` (for `n ≥ 10^19`, agreeing to 18+ digits) as `SciHi18`. -/
def binCountCoeffs18 (b : PrimeBin18) (rMax : Nat) : List SciHi18 :=
  if bleInt b.restCountHi.exp10 0 then
    let restNat : Nat :=
      if b.restCountHi.mant == 0 then 0
      else (ceilDiv b.restCountHi.mant (pow10Int (-b.restCountHi.exp10).toNat)).toNat
    let n := b.smallPrimes.length + restNat
    let lim := min n rMax
    let rec go : Nat → Nat → SciHi18 → List SciHi18 → List SciHi18
      | 0, _, _, acc => acc.reverse
      | rem + 1, r, prev, acc =>
        let chNext := SciHi18.divNatCeil (SciHi18.mul prev (SciHi18.ofNat (n + 1 - r))) r
        go rem (r + 1) chNext (chNext :: acc)
    go lim 1 SciHi18.one []
  else
    let nSci := SciHi18.add (SciHi18.ofNat b.smallPrimes.length) b.restCountHi
    let rec goSci : Nat → Nat → SciHi18 → List SciHi18 → List SciHi18
      | 0, _, _, acc => acc.reverse
      | rem + 1, r, prev, acc =>
        let ch := SciHi18.divNatCeil (SciHi18.mul prev nSci) r
        goSci rem (r + 1) ch (ch :: acc)
    goSci rMax 1 SciHi18.one []

/-- Linear-pass `O(cap)` count update for `SciHi18` rows. -/
def updCountRow18 (coeff : SciHi18) (kStart shift : Nat) (cur old : List SciHi18) : List SciHi18 :=
  if kStart ≥ cur.length then cur
  else
    let rec go (k : Nat) (curL oldShifted : List SciHi18) : List SciHi18 :=
      match curL with
      | [] => []
      | c :: cs =>
        if k ≥ kStart then
          match oldShifted with
          | [] => c :: go (k + 1) cs []
          | o :: os => SciHi18.add c (SciHi18.mul coeff o) :: go (k + 1) cs os
        else
          c :: go (k + 1) cs oldShifted
    go 0 cur (old.drop (kStart - shift))

/-- Linear-pass `O(cap)` count DP step. -/
def addCountBin18 (states : List SciHi18 × List SciHi18) (cost : Nat) (b : PrimeBin18) :
    List SciHi18 × List SciHi18 :=
  if cost == 0 || states.1.isEmpty then states
  else
    let rMax := (states.1.length - 1) / cost
    if rMax == 0 then states
    else
      let coeffs := binCountCoeffs18 b rMax
      let rec loopR (r : Nat) (cs : List SciHi18) (cur : List SciHi18 × List SciHi18) :
          List SciHi18 × List SciHi18 :=
        match cs with
        | [] => cur
        | ch :: rest =>
          let sh := r * cost
          let old0 := if r % 2 == 1 then states.2 else states.1
          let old1 := if r % 2 == 1 then states.1 else states.2
          let r0 := updCountRow18 ch (minCapOrd 0 r cost) sh cur.1 old0
          let r1 := updCountRow18 ch (minCapOrd 1 r cost) sh cur.2 old1
          loopR (r + 1) rest (r0, r1)
      loopR 1 coeffs states

/-- Run plain Rosser support-count DP across bins `1 .. zBin` up to capacity `cap`. -/
def runCountDp18 (bins18 : Nat → PrimeBin18) (zBin cap : Nat) : List SciHi18 × List SciHi18 :=
  let init := (List.replicate (cap + 1) SciHi18.one, List.replicate (cap + 1) SciHi18.one)
  let rec go : Nat → Nat → List SciHi18 × List SciHi18 → List SciHi18 × List SciHi18
    | 0, _, st => st
    | rem + 1, j, st => go rem (j + 1) (addCountBin18 st j (bins18 j))
  go zBin 1 init

/-- Linear-pass `O(cap)` weighted count + degree moment update (for folded-head upper & lower bounds). -/
def updWeightedRow18 (coeff : SciHi18) (kStart shift : Nat) (trackDeg : Bool)
    (curB curD oldB oldD : List SciHi18) : List SciHi18 × List SciHi18 :=
  if kStart ≥ curB.length then (curB, curD)
  else
    let rec go (k : Nat) (cB cD oB oD : List SciHi18) : List SciHi18 × List SciHi18 :=
      match cB, cD with
      | [], _ => ([], [])
      | b :: bs, d :: ds =>
        if k ≥ kStart then
          match oB, oD with
          | ob :: obs, od :: ods =>
            let b' := SciHi18.add b (SciHi18.mul coeff ob)
            let d' :=
              if trackDeg then
                SciHi18.add d (SciHi18.mul coeff (SciHi18.add od (SciHi18.mulNat shift ob)))
              else d
            let ⟨rb, rd⟩ := go (k + 1) bs ds obs ods
            (b' :: rb, d' :: rd)
          | _, _ =>
            let ⟨rb, rd⟩ := go (k + 1) bs ds [] []
            (b :: rb, d :: rd)
        else
          let ⟨rb, rd⟩ := go (k + 1) bs ds oB oD
          (b :: rb, d :: rd)
      | _, [] => (cB, [])
    let dropN := kStart - shift
    go 0 curB curD (oldB.drop dropN) (oldD.drop dropN)

/-- Linear-pass `O(cap)` folded weighted count + degree DP step. -/
def addWeightedBin18 (base degs : List SciHi18 × List SciHi18) (cost : Nat) (b : PrimeBin18)
    (trackDeg : Bool) : (List SciHi18 × List SciHi18) × (List SciHi18 × List SciHi18) :=
  if cost == 0 || base.1.isEmpty then (base, degs)
  else
    let rMax := (base.1.length - 1) / cost
    if rMax == 0 then (base, degs)
    else
      let coeffs := binCountCoeffs18 b rMax
      let rec loopR (r : Nat) (cs : List SciHi18)
          (curB curD : List SciHi18 × List SciHi18) :
          (List SciHi18 × List SciHi18) × (List SciHi18 × List SciHi18) :=
        match cs with
        | [] => (curB, curD)
        | ch :: rest =>
          let sh := r * cost
          let oldB0 := if r % 2 == 1 then base.2 else base.1
          let oldD0 := if r % 2 == 1 then degs.2 else degs.1
          let oldB1 := if r % 2 == 1 then base.1 else base.2
          let oldD1 := if r % 2 == 1 then degs.1 else degs.2
          let ⟨b0, d0⟩ := updWeightedRow18 ch (minCapOrd 0 r cost) sh trackDeg curB.1 curD.1 oldB0 oldD0
          let ⟨b1, d1⟩ := updWeightedRow18 ch (minCapOrd 1 r cost) sh trackDeg curB.2 curD.2 oldB1 oldD1
          loopR (r + 1) rest (b0, b1) (d0, d1)
      loopR 1 coeffs base degs

/-- Pad/clamp a head profile list `(mass, deg)` (at exponent `profExp`) to length `cap + 1` as `SciHi18`. -/
def seedFromHeadProfile (prof : List (Int × Int)) (profExp : Int) (cap : Nat) :
    List SciHi18 × List SciHi18 :=
  match prof with
  | [] => (List.replicate (cap + 1) SciHi18.zero, List.replicate (cap + 1) SciHi18.zero)
  | first :: _ =>
    let rec go : Nat → List (Int × Int) → Int × Int → List SciHi18 × List SciHi18
      | 0, _, _ => ([], [])
      | rem + 1, [], last =>
        let m := SciHi18.normPos last.1 profExp
        let d := SciHi18.normPos last.2 profExp
        let ⟨rm, rd⟩ := go rem [] last
        (m :: rm, d :: rd)
      | rem + 1, hd :: tl, _ =>
        let m := SciHi18.normPos hd.1 profExp
        let d := SciHi18.normPos hd.2 profExp
        let ⟨rm, rd⟩ := go rem tl hd
        (m :: rm, d :: rd)
    go (cap + 1) prof first

/-- Run folded weighted DP from certified `(headProf0, headProf1)` seeds over bins `headBins + 1 .. zBin`. -/
def runFoldedDp18 (bins18 : Nat → PrimeBin18) (headBins zBin cap : Nat)
    (headProf0 headProf1 : List (Int × Int)) (profExp : Int) (trackDeg : Bool) :
    (List SciHi18 × List SciHi18) × (List SciHi18 × List SciHi18) :=
  let ⟨b0, d0⟩ := seedFromHeadProfile headProf0 profExp cap
  let ⟨b1, d1⟩ := seedFromHeadProfile headProf1 profExp cap
  let steps := if zBin ≥ headBins then zBin - headBins else 0
  let rec go : Nat → Nat → List SciHi18 × List SciHi18 → List SciHi18 × List SciHi18 →
      (List SciHi18 × List SciHi18) × (List SciHi18 × List SciHi18)
    | 0, _, curB, curD => (curB, curD)
    | rem + 1, j, curB, curD =>
      let ⟨nB, nD⟩ := addWeightedBin18 curB curD j (bins18 j) trackDeg
      go rem (j + 1) nB nD
  go steps (headBins + 1) (b0, b1) (d0, d1)

/-- Folded-head prime blocks `(prime, binCost)` for all 4 `(stepInv, foldPrime)` configs used in `Chunk01..18`. -/
def ordFoldBlock (stepInv foldPrime : Nat) : Nat × List (Nat × Nat) :=
  if stepInv == 16 && foldPrime == 19 then
    (48, [(3, 18), (5, 26), (7, 32), (11, 39), (13, 42), (17, 46), (19, 48)])
  else if stepInv == 16 && foldPrime == 47 then
    (62, [(3, 18), (5, 26), (7, 32), (11, 39), (13, 42), (17, 46), (19, 48),
          (23, 51), (29, 54), (31, 55), (37, 58), (41, 60), (43, 61), (47, 62)])
  else if stepInv == 8 && foldPrime == 19 then
    (24, [(3, 9), (5, 13), (7, 16), (11, 20), (13, 21), (17, 23), (19, 24)])
  else if stepInv == 8 && foldPrime == 47 then
    (31, [(3, 9), (5, 13), (7, 16), (11, 20), (13, 21), (17, 23), (19, 24),
          (23, 26), (29, 27), (31, 28), (37, 29), (41, 30), (43, 31), (47, 31)])
  else (0, [])

/-- Exact `σ = 0` head-mask table `(phi, degree, sign, threshUp, threshLo, primCount)`. -/
def buildHeadMasks (block : List (Nat × Nat)) : List (Nat × Nat × Int × Nat × Nat × Nat) :=
  block.foldl (fun acc ⟨p, cost⟩ =>
    let extra := acc.map fun ⟨ph, deg, sgn, tU, tL, pc⟩ =>
      ((p - 1) * ph, cost + deg, -sgn, max (3 * cost + 1) (cost + tL), cost + tU, (p - 2) * pc)
    acc ++ extra) [(1, 0, 1, 0, 0, 1)]

/-- Fast `O(d * 2^d)` sum-over-supersets transform on a `2^d`-length `List Int`:
    transforms `a[c]` into `b[u] = ∑_{c ⊇ u} a[c]` in `d` linear passes of `zipWith`! -/
def sosSuperset (d : Nat) (xs : List Int) : List Int :=
  let rec pass : Nat → Nat → List Int → List Int
    | 0, _, cur => cur
    | rem + 1, halfBlock, cur =>
      let rec chunk : Nat → List Int → List Int
        | 0, l => l
        | f + 1, l =>
          if l.isEmpty then []
          else
            let lo := l.take halfBlock
            let rest1 := l.drop halfBlock
            let hi := rest1.take halfBlock
            let rest2 := rest1.drop halfBlock
            let lo' := List.zipWith (· + ·) lo hi
            lo' ++ hi ++ chunk f rest2
      pass rem (halfBlock * 2) (chunk (cur.length + 1) cur)
  pass d 1 xs

/-- Exact `σ = 0` folded-head profile evaluation at capacity `k` using `O(d * 2^d)` SOS DP! -/
def evalHeadProfileAt (block : List (Nat × Nat)) (side : Nat) (prim : Bool) (k : Nat) : Int × Int :=
  let entries := buildHeadMasks block
  let denom : Int :=
    match entries.reverse with
    | [] => 1
    | last :: _ => (last.1 : Int)
  let rawCoeff : List Int := entries.map fun ⟨ph, _, sgn, tU, tL, _⟩ =>
    let th := if side == 0 then tU else tL
    if th ≤ k then sgn * (denom / (ph : Int)) else 0
  let signed := sosSuperset block.length rawCoeff
  let rec sumW : List Int → List (Nat × Nat × Int × Nat × Nat × Nat) → Int → Int → Int × Int
    | [], _, ms, mm => (ceilDiv (ms * OrdS18) denom, ceilDiv (mm * OrdS18) denom)
    | sg :: sgs, ⟨ph, deg, _, _, _, pc⟩ :: es, ms, mm =>
      let w : Int := if prim then (pc : Int) else (ph : Int)
      let inc : Int := (Int.natAbs sg : Int) * w
      sumW sgs es (ms + inc) (mm + inc * (deg : Int))
    | _, [], ms, mm => (ceilDiv (ms * OrdS18) denom, ceilDiv (mm * OrdS18) denom)
  sumW signed entries 0 0

/-! ## Section 4: `DpRowTab` Checker & Cell Ordinary Scalar Checker -/

/-- Verify all rows in `DpRowTab` belonging to `dpCfgId` against precomputed 18-digit DP tables! -/
def checkDpTabForCfg (dpCfgId : Nat) (gapUp18 : List Int) (cntUp18 : List SciHi18)
    (foldUpB0 foldUpD0 foldUpBP foldUpDP : List SciHi18) (hasPlain hasFold hasPrim : Bool) :
    DpRowTab → Bool
  | .empty => true
  | .node row ev od =>
    let okRow : Bool :=
      match row with
      | .plain id k gapHi countSci =>
        if id != dpCfgId then true
        else if !hasPlain then false
        else
          let g28 := gapUp18.getD k (-1)
          bleInt 0 g28 &&
          bleInt (ceilDiv g28 OrdS18) gapHi &&
          SciHi18.leSciHi (cntUp18.getD k SciHi18.zero) countSci
      | .folded id k md gapHi fCountSci fDegSci =>
        if id != dpCfgId then true
        else if !hasFold then false
        else
          let g28 := gapUp18.getD k (-1)
          let gOk := bleInt 0 g28 && bleInt (ceilDiv g28 OrdS18) gapHi
          if md == 2 then
            gOk && hasPrim &&
            SciHi18.leSciHi (foldUpBP.getD k SciHi18.zero) fCountSci &&
            SciHi18.leSciHi (foldUpDP.getD k SciHi18.zero) fDegSci
          else if md == 1 then
            gOk &&
            SciHi18.leSciHi (foldUpB0.getD k SciHi18.zero) fCountSci &&
            SciHi18.leSciHi (foldUpD0.getD k SciHi18.zero) fDegSci
          else
            gOk &&
            SciHi18.leSciHi (foldUpB0.getD k SciHi18.zero) fCountSci
      | .pruned _ _ _ => true
    okRow &&
    checkDpTabForCfg dpCfgId gapUp18 cntUp18 foldUpB0 foldUpD0 foldUpBP foldUpDP
      hasPlain hasFold hasPrim ev &&
    checkDpTabForCfg dpCfgId gapUp18 cntUp18 foldUpB0 foldUpD0 foldUpBP foldUpDP
      hasPlain hasFold hasPrim od

/-- Compute `10^18`-scaled lower bound `volLo18 ≤ ∏_{j=1}^{zBin} (survLo28 / 10^28) ≤ V_all(Z) ≤ V_N(Z)`. -/
def computeVolLo18 (bins18 : Nat → PrimeBin18) (zBin : Nat) : Int :=
  let rec go : Nat → Nat → Int → Int
    | 0, _, acc => acc / SCALE
    | rem + 1, j, acc => go rem (j + 1) ((acc * (bins18 j).survLo18) / S28)
  go zBin 1 S28

/-- Sum `box.squareMassHi` over bins `jStart .. jEnd` inclusive (for the 16 cells with `ordCap/2 < 13*stepInv`). -/
def sumBinSquareMass (bins : BinTab) (jStart jEnd : Nat) : Int :=
  let rec go : Nat → Nat → Int → Int
    | 0, _, acc => acc
    | f + 1, j, acc =>
      if j > jEnd then acc
      else
        match bins.get j with
        | none => -1
        | some box =>
          if bltInt box.squareMassHi 0 then -1
          else go f (j + 1) (acc + box.squareMassHi)
  go (jEnd + 1 - jStart + 1) jStart 0

/-- Complete verification of EVERY ordinary scalar field of `FiniteCellCert` (`volumeLo`, `unitSci`,
    `foldDelUnitSci`, `treeChainUnitSci`, `treeDelUnitSci`, `extraHi`, `tailHi`, `endpointOrdHi`,
    `lowerGapHi`, `lowerCountSci`, `lowerFoldCntSci`, `lowerFoldDegSci`) from `bins18` and DP outputs! -/
def checkCellOrdScalars (grid : SharedPrimeGrid) (bins18 : Nat → PrimeBin18) (c : FiniteCellCert)
    (gapLo18 : Int) (cntLo18 fCntLo18 fDegLo18 : SciHi18) : Bool :=
  let v18 := computeVolLo18 bins18 c.zBin
  if bleInt v18 0 || c.aDen == 0 || c.bDen == 0 || c.stepInv == 0 then false
  else
    let vNat := v18.toNat
    let s18Nat := OrdS18.toNat
    let volOk := bleInt (c.volumeLo * S18_TO_10) v18
    let (norm, maxNum, maxDen) : Nat × Nat × Nat :=
      match c.mode with
      | .quad => (6, 1, 4)
      | .linear => (2, 1, 1)
    let unitOk := checkRatExpNegLeSci (norm * s18Nat) vNat c.aNum (2 * c.aDen) c.unitSci
    let blkLen : Nat :=
      if c.ordFoldPrime == 0 then 0
      else if c.ordFoldPrime == 19 then 7
      else if c.ordFoldPrime == 47 then 14
      else 0
    let foldDelOk :=
      if c.ordFoldPrime == 0 then true
      else
        (blkLen > 0) &&
        checkRatExpNegLeSci
          (maxNum * norm * c.bNum * blkLen * s18Nat) (maxDen * c.bDen * vNat)
          c.aNum c.aDen c.foldDelUnitSci
    let treeChainOk :=
      checkRatExpNegLeSci (maxNum * c.bNum) (maxDen * c.bDen) c.aNum (2 * c.aDen) c.treeChainUnitSci
    let treeDelOk :=
      checkRatExpNegLeSci
        (maxNum * norm * c.bNum * s18Nat) (maxDen * c.bDen * vNat)
        c.aNum c.aDen c.treeDelUnitSci
    let extraOk :=
      match c.mode with
      | .quad =>
        let polyNum := 3 * c.bNum * c.bNum + 30 * c.bNum * c.bDen + 50 * c.bDen * c.bDen
        let polyDen := c.bDen * c.bDen
        checkRatExpNegLeScale polyNum polyDen c.aNum (2 * c.aDen) c.extraHi
      | .linear => c.extraHi == 0
    let cut := c.ordCap / 2
    let tailOk :=
      if cut ≥ 13 * c.stepInv then
        checkRatInvExpSubOneLeScale (c.bNum * s18Nat) (2 * c.bDen * vNat) cut c.stepInv c.tailHi
      else
        let jHi := 14 * c.stepInv
        let sqHead := sumBinSquareMass grid.bins (cut + 1) jHi
        if bltInt sqHead 0 then false
        else
          let tailRemHi : Int := 8316
          checkRatInvExpSubOneLeScale 1 1 14 1 tailRemHi &&
          let totSq := sqHead + tailRemHi
          bleInt ((c.bNum : Int) * totSq * OrdS18) (2 * (c.bDen : Int) * v18 * c.tailHi)
    let endOk :=
      checkRatExpNegLeScale
        (3 * maxNum * norm * c.aNum * s18Nat) (maxDen * c.aDen * vNat)
        c.aNum (2 * c.aDen) c.endpointOrdHi
    let lGapOk := bleInt 0 gapLo18 && bleInt (ceilDiv gapLo18 OrdS18) c.lowerGapHi
    let lCntOk :=
      if c.lowerMode == 0 then
        SciHi18.leSciHi cntLo18 c.lowerCountSci
      else if c.lowerMode == 2 then
        SciHi18.leSciHi fCntLo18 c.lowerFoldCntSci &&
        SciHi18.leSciHi fDegLo18 c.lowerFoldDegSci
      else false
    volOk && unitOk && foldDelOk && treeChainOk && treeDelOk &&
    extraOk && tailOk && endOk && lGapOk && lCntOk

/-- Verify EVERY `.pruned md treeIdx totNoExtraHi` row occurring in `c.firstWits` / `c.squareWits`:
    1. `tm.numPrimes == expectedNumPrimes` (exact count of odd primes `≤ exp(c.zBin / c.stepInv)`!)
    2. When `md == 0`, `totNoExtraHi` upper-bounds the progression coefficient at
       `occupied / stepInv + treeMaxLog18 treeIdx / OrdS18`! -/
def checkPrunedRowAt (grids : SharedPrimeGrids) (dpTab : DpRowTab)
    (treeMaxLog18 : Nat → Int) (c : FiniteCellCert) (expectedNumPrimes pPower j rowIdx : Nat) : Bool :=
  match dpTab.get rowIdx with
  | none => false
  | some (.plain _ _ _ _) => true
  | some (.folded _ _ _ _ _ _) => true
  | some (.pruned md treeIdx totNoExtraHi) =>
    match grids.treeMetaTab.get treeIdx with
    | none => false
    | some tm =>
      if tm.numPrimes != expectedNumPrimes then false
      else if md != 0 then true
      else
        let tLog18 := treeMaxLog18 treeIdx
        if bltInt tLog18 0 then false
        else
          let modNum : Nat := pPower * j * OrdS18.toNat + tLog18.toNat * c.stepInv
          let modDen : Nat := c.stepInv * OrdS18.toNat
          match c.mode with
          | .quad => checkBetaZeroBound modNum modDen modNum modDen totNoExtraHi
          | .linear =>
            let ok1 :=
              bleInt (((3127 * (800 * c.bDen) + 500 * c.bNum : Nat) : Int) * SCALE)
                (((500 * 800 * c.bDen : Nat) : Int) * totNoExtraHi)
            let ok2 :=
              bleInt (((43 * modNum * (800 * c.bDen) + 80 * modDen * c.bNum : Nat) : Int) * SCALE)
                (((80 * modDen * 800 * c.bDen : Nat) : Int) * totNoExtraHi)
            ok1 && ok2

def checkRunLoopPruned (grids : SharedPrimeGrids) (dpTab : DpRowTab)
    (treeMaxLog18 : Nat → Int) (c : FiniteCellCert) (expectedNumPrimes pPower : Nat) :
    Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | rem + 1, j, rowIdx, step =>
    checkPrunedRowAt grids dpTab treeMaxLog18 c expectedNumPrimes pPower j rowIdx &&
    checkRunLoopPruned grids dpTab treeMaxLog18 c expectedNumPrimes pPower rem (j + 1) (rowIdx + step) step

def checkTokenListPruned (grids : SharedPrimeGrids) (dpTab : DpRowTab)
    (treeMaxLog18 : Nat → Int) (c : FiniteCellCert) (expectedNumPrimes pPower : Nat) :
    Nat → List Nat → Bool
  | _, [] => true
  | j, tok :: rest =>
    let runLen := tok % 512
    let rem := tok / 512
    let step := rem % 2
    let rowIdx := rem / 2
    checkRunLoopPruned grids dpTab treeMaxLog18 c expectedNumPrimes pPower runLen j rowIdx step &&
    checkTokenListPruned grids dpTab treeMaxLog18 c expectedNumPrimes pPower (j + runLen) rest

def checkWitRunTreePruned (grids : SharedPrimeGrids) (dpTab : DpRowTab)
    (treeMaxLog18 : Nat → Int) (c : FiniteCellCert) (expectedNumPrimes pPower : Nat) :
    Nat → WitRunTree → Option Nat
  | j, .empty => some j
  | j, .leaf toks =>
    if checkTokenListPruned grids dpTab treeMaxLog18 c expectedNumPrimes pPower j toks then
      some (j + toks.foldl (fun a tok => a + tok % 512) 0)
    else none
  | j, .branch l r =>
    match checkWitRunTreePruned grids dpTab treeMaxLog18 c expectedNumPrimes pPower j l with
    | none => none
    | some jMid => checkWitRunTreePruned grids dpTab treeMaxLog18 c expectedNumPrimes pPower jMid r

/-- Check ALL pruned-row occurrences in both `c.firstWits` and `c.squareWits`. -/
def checkCellPrunedRows (grids : SharedPrimeGrids) (dpTab : DpRowTab)
    (treeMaxLog18 : Nat → Int) (c : FiniteCellCert) (expectedNumPrimes : Nat) : Bool :=
  (checkWitRunTreePruned grids dpTab treeMaxLog18 c expectedNumPrimes 1 (c.zBin + 1) c.firstWits).isSome &&
  (checkWitRunTreePruned grids dpTab treeMaxLog18 c expectedNumPrimes 2 (c.zBin + 1) c.squareWits).isSome

/-- Verify `grid.betaZeroTab` entries `0 .. maxK` against `checkBetaZeroBound`. -/
def checkBetaZeroTabRange (grid : SharedPrimeGrid) (maxK : Nat) : Bool :=
  let rec go : Nat → Nat → Bool
    | 0, _ => true
    | rem + 1, k =>
      checkBetaZeroBound k grid.stepInv k grid.stepInv (grid.betaZeroTab.get k) &&
      go rem (k + 1)
  go (maxK + 1) 0

/-- Verify quadratic auxiliary fields (`qMom1NoExtraHi`, `qMom2NoExtraHi`, `qPrim1NoExtraHi`, `qPrim2NoExtraHi`)
    for every bin `1 ≤ j ≤ maxJ` of a `.quad` grid (`stepInv ∈ {16, 8}`). -/
def checkGridQuadBinsRange (grid : SharedPrimeGrid) (maxJ : Nat) : Bool :=
  let rec go : Nat → Nat → Bool
    | 0, _ => true
    | rem + 1, j =>
      (match grid.bins.get j with
       | none => false
       | some box =>
         checkBetaZeroBound j grid.stepInv (j - 1) grid.stepInv box.qMom1NoExtraHi &&
         checkBetaZeroBound (2 * j) grid.stepInv (2 * (j - 1)) grid.stepInv box.qMom2NoExtraHi &&
         (if j ≥ 2 then
            checkQPrimBase 1 j grid.stepInv box.qPrim1NoExtraHi &&
            checkQPrimBase 2 j grid.stepInv box.qPrim2NoExtraHi
          else true)) &&
      go rem (j + 1)
  go maxJ 1

end BuchstabSwitchingK2.FiniteSlabs
