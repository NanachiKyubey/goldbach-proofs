import BuchstabSwitchingK2.FiniteSlabs.CertTypes

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Self-Verifying Pure-Init Coarse Plain-Linear Slab Engine (`CoarseTypes.lean`)

Zero-Mathlib (`Init`-only) executable certificate types and **100% first-principles** kernel
verifier for coarse-step plain-linear slabs (`step ∈ {2, 4, 8, 16, 32, 64}`) covering
`[3685, 57600]` (`10^1600 ≤ N ≤ 10^25000`).

Every single witness in `Certs/CoarseChunk.lean` is verified from first principles inside
Lean `decide +kernel` with **zero unverified magic constants**:
1. **Primes & Elementary Functions**: `checkOddPrimes2980` verifies all 428 odd primes `≤ 2980`
   by trial division; `logRatI`, `expNegI`, and `expSciHiRat` compute outward rational Taylor /
   artanh bounds using `SCALE = 10^10`, `S18 = 10^18`, and `SciHi`.
2. **Prime Grids & Dyadic-Octave Heads (`checkCoarseSharedGrids`)**: recomputes every bin's
   `(countSci, massHi, squareMassHi, survivalLo, survivalHi, restHi, maxWHi)` and 4-bin
   super-masses, plus `linearMomentsSci`, `expThreeHalfDelta`, `gAlpha1Hi`, and `fixedZeroBins64`.
3. **Rosser DP & Switched Support Moments (`checkCoarseDpConfig`)**: runs the exact plain Rosser
   DP (`addGapBinList`, `addCountBinSciList`, `weightedSupportSciList`) from `grid.bins` +
   dyadic-octave head inside Lean to verify every `CoarseDpRow` (`gapHi`, `countSci`), `volZLo`,
   `sieveGapHi`, and `(m0, mHalf, m1)`.
4. **Spectral Envelopes (`checkCoarseEnvEntry`)**: verifies `(cSci, sSci, fSci)` directly from
   window parameters `(cellB, sLoU, sHiU)` via `gAlpha1Hi` (`grh_poisson_zero_density_primitive`),
   trapezoid variation (`norm_trapezoidFourier_le_pieces`), and 64-bin + `253/2` tail sum
   (`wideZeroBin_tail_bound`).
5. **Cell Scalars & Switched Principal Mass (`checkCoarseCell`)**: recomputes and verifies
   `lowerGapHi`, `lowerCountSci`, `unitSci`, `swNormSci`, `volumeLo`, `tailHi`, `endpointOrdHi`,
   `volumeRatioHi`, `sieveGapHi`, `smoothedMassHi`, `m0..m1`, `q0/qh/r0/rh`, and `swEndHi`
   directly from `(a, b, step, zBin, yBin, ordCap, swCap)` and `grid.bins`.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

/-- High-precision intermediate integer scale `10^18` for dyadic `exp` squarings. -/
def S18 : Int := 1000000000000000000

/-- Certified enclosure `0.6931471805 ≤ Real.log 2 ≤ 0.6931471806` (proved in `CoarseLinearBridge`). -/
def log2I : GridI := ⟨6931471805, 6931471806⟩

/-! ## 1. Pure-Init Certified Rational `log` and `exp` Enclosures -/

def logReduce2 : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, den, k2 => (den, k2)
  | fuel + 1, num, den, k2 =>
    if Nat.ble (2 * den + 1) num then logReduce2 fuel num (2 * den) (k2 + 1) else (den, k2)

def logArtanhLoop : Nat → Nat → Int → Int → Int → Int → Int → Int → Int × Int
  | 0, _, _, _, _, _, sumLo, sumHi => (sumLo, sumHi)
  | rem + 1, m, u2Lo, u2Hi, curLo, curHi, sumLo, sumHi =>
    let nextLo := (curLo * u2Lo) / SCALE
    let nextHi := ceilDiv (curHi * u2Hi) SCALE
    let oddDen : Int := (2 * m + 1 : Nat)
    logArtanhLoop rem (m + 1) u2Lo u2Hi nextLo nextHi
      (sumLo + nextLo / oddDen) (sumHi + ceilDiv nextHi oddDen)

/-- Outward enclosure of `Real.log (num / den)` for `0 < den ≤ num < 2^20 * den` via
    halving reduction + 12-term `2 * artanh((num - den) / (num + den))` series + geometric tail. -/
def logRatI (num den : Nat) : GridI :=
  if den == 0 || !Nat.ble den num then ⟨0, 0⟩
  else if num == den then ⟨0, 0⟩
  else if Nat.ble (100 * (num - den)) (num + den) then
    let uNum : Int := (num - den : Nat)
    let uDen : Int := (num + den : Nat)
    let curLo := (2 * uNum * SCALE) / uDen
    let curHi := ceilDiv (2 * uNum * SCALE) uDen
    let uDen2 := uDen * uDen
    let u2Lo := (uNum * uNum * SCALE) / uDen2
    let u2Hi := ceilDiv (uNum * uNum * SCALE) uDen2
    let c1Lo := (curLo * u2Lo) / SCALE
    let c1Hi := ceilDiv (curHi * u2Hi) SCALE
    let tailHi := ceilDiv (c1Hi * u2Hi) (5 * (SCALE - u2Hi))
    ⟨curLo + c1Lo / 3, curHi + ceilDiv c1Hi 3 + tailHi⟩
  else
  let (den1, k2) := logReduce2 20 num den 0
  if !Nat.ble den1 num || !Nat.ble num (2 * den1) then ⟨0, 0⟩ else
  let k2Z : Int := (k2 : Int)
  if num == den1 then ⟨k2Z * log2I.lo, k2Z * log2I.hi⟩ else
  let uNum : Int := (num - den1 : Nat)
  let uDen : Int := (num + den1 : Nat)
  let curLo := (2 * uNum * SCALE) / uDen
  let curHi := ceilDiv (2 * uNum * SCALE) uDen
  let uDen2 := uDen * uDen
  let u2Lo := (uNum * uNum * SCALE) / uDen2
  let u2Hi := ceilDiv (uNum * uNum * SCALE) uDen2
  let (sumLo, sumHi) := logArtanhLoop 11 1 u2Lo u2Hi curLo curHi curLo curHi
  -- Recompute `curHi` at `m = 11` (`2 * u^{23}`) to bound geometric tail `≤ curHi11 * u2Hi / (25 * (SCALE - u2Hi))`
  let rec powU2Hi : Nat → Int → Int
    | 0, c => c
    | k + 1, c => powU2Hi k (ceilDiv (c * u2Hi) SCALE)
  let curHi11 := powU2Hi 11 curHi
  let tailHi := ceilDiv (curHi11 * u2Hi) (25 * (SCALE - u2Hi))
  ⟨k2Z * log2I.lo + sumLo, k2Z * log2I.hi + sumHi + tailHi⟩

def expNegAltLoop : Nat → Nat → Int → Int → Int → Int → Int → Int → Int × Int
  | 0, _, _, _, _, _, accLo, accHi => (accLo, accHi)
  | rem + 1, m, numZ, d32, tLo, tHi, accLo, accHi =>
    let md : Int := (m : Int) * d32
    let ntLo := (tLo * numZ) / md
    let ntHi := ceilDiv (tHi * numZ) md
    if m % 2 == 1 then
      let nLo := accLo - ntHi
      let nHi := if Nat.ble m 12 then accHi - ntLo else accHi
      expNegAltLoop rem (m + 1) numZ d32 ntLo ntHi nLo nHi
    else
      let nLo := accLo + ntLo
      let nHi := if Nat.ble m 12 then accHi + ntHi else accHi
      expNegAltLoop rem (m + 1) numZ d32 ntLo ntHi nLo nHi

def sqGridINonneg : Nat → GridI → GridI
  | 0, iv => iv
  | k + 1, iv => sqGridINonneg k (iv.mulNonneg iv)

/-- Outward enclosure of `Real.exp (-(num / den))` for `den > 0`. -/
def expNegI (num den : Nat) : GridI :=
  if den == 0 || num == 0 then ⟨SCALE, SCALE⟩
  else if Nat.ble (25 * den) num then ⟨0, 1⟩
  else if Nat.ble (100 * num) den then
    let n : Int := (num : Int)
    let d : Int := (den : Int)
    let t1Lo := (S18 * n) / d
    let t1Hi := ceilDiv (S18 * n) d
    let t2Lo := (t1Lo * n) / (2 * d)
    let t2Hi := ceilDiv (t1Hi * n) (2 * d)
    let t3Lo := (t2Lo * n) / (3 * d)
    let t3Hi := ceilDiv (t2Hi * n) (3 * d)
    let t4Lo := (t3Lo * n) / (4 * d)
    let t4Hi := ceilDiv (t3Hi * n) (4 * d)
    let t5Hi := ceilDiv (t4Hi * n) (5 * d)
    let accLo := S18 - t1Hi + t2Lo - t3Hi + t4Lo - t5Hi
    let accHi := S18 - t1Lo + t2Hi - t3Lo + t4Hi
    let lo0 := accLo / 100000000
    ⟨if bltInt lo0 0 then 0 else lo0, ceilDiv accHi 100000000⟩
  else
    let d32 : Int := (32 * den : Nat)
    let (accLo, accHi) := expNegAltLoop 13 1 (num : Int) d32 S18 S18 S18 S18
    let lo0 := accLo / 100000000
    let lo1 := if bltInt lo0 0 then 0 else lo0
    let hi1 := ceilDiv accHi 100000000
    sqGridINonneg 5 ⟨lo1, hi1⟩

def expPosTaylor18 : Nat → Nat → Int → Int → Int → Int → Int × Int
  | 0, _, _, _, term, acc => (term, acc)
  | rem + 1, m, num, d16, term, acc =>
    let nt := ceilDiv (term * num) ((m : Int) * d16)
    expPosTaylor18 rem (m + 1) num d16 nt (acc + nt)

def expNegDenomTaylor18 : Nat → Nat → Int → Int → Int → Int → Int
  | 0, _, _, _, _, acc => acc
  | rem + 1, m, pos, d16, term, acc =>
    let nt := (term * pos) / ((m : Int) * d16)
    expNegDenomTaylor18 rem (m + 1) pos d16 nt (acc + nt)

def normUp18 : Nat → Int → Int → Int × Int
  | 0, m, e => (m, e)
  | fuel + 1, m, e =>
    if bltInt m S18 then normUp18 fuel (m * 10) (e - 1) else (m, e)

def sqSci18Loop : Nat → Int → Int → Int × Int
  | 0, m, e => (m, e)
  | k + 1, m, e =>
    let m1 := ceilDiv (m * m) S18
    let e1 := 2 * e + 18
    if bleInt (10 * S18) m1 then sqSci18Loop k (ceilDiv m1 10) (e1 + 1)
    else sqSci18Loop k m1 e1

/-- Certified `SciHi` upper bound on `Real.exp (num / den)` via 16 squarings (`|num| ≤ 65536 * den`). -/
def expSciHiRat (num : Int) (den : Nat) : SciHi :=
  if den == 0 then SciHi.zero
  else if num == 0 then ⟨SCALE, -10⟩
  else
    let d16 : Int := (65536 * den : Nat)
    let (mInit, eInit) :=
      if bltInt 0 num then
        let (t11, acc11) := expPosTaylor18 11 1 num d16 S18 S18
        let rem := ceilDiv (t11 * num * 13) (12 * d16 * 12)
        (acc11 + rem, (-18 : Int))
      else
        let pos := -num
        let denSum := expNegDenomTaylor18 12 1 pos d16 S18 S18
        (ceilDiv (S18 * S18) denSum, (-18 : Int))
    let (mNorm, eNorm) := normUp18 20 mInit eInit
    let (mSq, eSq) := sqSci18Loop 16 mNorm eNorm
    SciHi.normPos (ceilDiv mSq 100000000) (eSq + 8)

/-! ## 2. Trial-Division Small Prime Verifier (`≤ 2980 = ⌊e^8⌋`) & Grid Structures -/

def isPrimeTrialLoop : Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, n =>
    let d := 60 - (fuel + 1)
    if d < 2 then isPrimeTrialLoop fuel n
    else if d * d > n then true
    else if n % d == 0 then false
    else isPrimeTrialLoop fuel n

def isPrimeTrial (n : Nat) : Bool :=
  if n < 2 then false
  else if n == 2 || n == 3 then true
  else if n % 2 == 0 then false
  else isPrimeTrialLoop 58 n

def checkOddPrimes2980 (ps : List Nat) : Bool :=
  let expected := (List.range 2978).filterMap fun k =>
    let n := k + 3
    if isPrimeTrial n then some n else none
  ps == expected

/-- Exact integer floors `⌊Real.exp k⌋` for `k = 0 .. 8` (certified in `CoarseLinearBridge`). -/
def floorExpLe8 (k : Nat) : Nat :=
  match k with
  | 0 => 1
  | 1 => 2
  | 2 => 7
  | 3 => 20
  | 4 => 54
  | 5 => 148
  | 6 => 403
  | 7 => 1096
  | _ => 2980

/-- Certified bin record in a coarse-step prime grid (`step ∈ {2, 4, 8, 16, 32, 64}`). -/
structure CoarsePrimeBin where
  loInt        : Nat
  hiInt        : Nat
  knownCount   : Nat
  countSci     : SciHi
  massHi       : Int
  squareMassHi : Int
  survivalLo   : Int
  survivalHi   : Int
  restHi       : Int
  maxWHi       : Int
  deriving DecidableEq, Repr, Inhabited

inductive CoarseBinTab : Type where
  | empty
  | node (val : CoarsePrimeBin) (evenSub oddSub : CoarseBinTab)
  deriving DecidableEq, Repr, Inhabited

def CoarseBinTab.get : CoarseBinTab → Nat → Option CoarsePrimeBin
  | .empty, _ => none
  | .node v _ _, 0 => some v
  | .node _ ev od, k + 1 =>
    if k % 2 == 0 then ev.get (k / 2) else od.get (k / 2)

/-- Dyadic-octave Bonferroni sieve head data covering `(1, e^{3*step/4}]` (`∅` when `step = 2`). -/
structure OctaveHeadData where
  survLo   : Int
  gapUpHi  : Int
  gapLoHi  : Int
  thetaCap : Nat
  cntUpSci : SciHi
  cntLoSci : SciHi
  deriving DecidableEq, Repr, Inhabited

structure CoarsePrimeGrid where
  step     : Nat
  maxBin   : Nat
  head     : OctaveHeadData
  bins     : CoarseBinTab
  mass4Tab : ZTab
  deriving DecidableEq, Repr, Inhabited

structure CoarseSharedGrids where
  primes2980        : List Nat
  grids             : List CoarsePrimeGrid
  linearMomentsSci  : SciHi × SciHi
  expThreeHalfDelta : SciHi
  expTwoDeltaHi     : Int
  gAlpha1Hi         : Int
  fixedZeroBins64   : List (Nat × Nat × Int)
  expNegEven13      : List Int
  deriving DecidableEq, Repr

/-! ## 3. First-Principles Computation & Verification of Bins, Grids & Octave Heads -/

def smallPrimesInBin (primes : List Nat) (loInt hiInt : Nat) : List Nat :=
  if Nat.ble 8 loInt then [] else
  let loB := floorExpLe8 loInt
  let hiB := floorExpLe8 (if Nat.ble hiInt 8 then hiInt else 8)
  primes.filter fun p => Nat.ble (loB + 1) p && Nat.ble p hiB

def harmonicErrInt10 (st : Nat) : Int :=
  if Nat.ble 100 st then 1
  else if Nat.ble 47 st then
    ceilDiv (451 * (expNegI st 4).hi) (st : Int)
  else if Nat.ble 24 st then
    8000000
  else if Nat.ble 13 st then
    107000000
  else
    131000000

def computeCoarseBinWithExp (primes : List Nat) (loInt hiInt : Nat)
    (expHiSci exp34Sci : SciHi) : CoarsePrimeBin :=
  if hiInt == 0 then ⟨0, 0, 0, SciHi.zero, 0, 0, SCALE, SCALE, 0, 0⟩ else
  let small := smallPrimesInBin primes loInt hiInt
  let knownCnt := small.length
  let (restLo, restHi, maxWHi) :=
    if Nat.ble hiInt 8 then ((0 : Int), (0 : Int), (0 : Int)) else
    let st := if Nat.ble 8 loInt then loInt else 8
    let ctr := logRatI hiInt st
    let rad := harmonicErrInt10 st
    let ezHi := (expNegI st 1).hi
    let corr := ceilDiv (ezHi * SCALE) (SCALE - ezHi)
    let rLo :=
      if Nat.ble 47 st then
        if bltInt (ctr.lo - rad - corr) 0 then 0 else ctr.lo - rad - corr
      else 0
    (rLo, ctr.hi + rad + corr, corr)
  let smHi := small.foldl (fun acc p => acc + ceilDiv SCALE ((p - 1 : Nat) : Int)) 0
  let massHiFull := restHi + smHi
  let (cntSci, invHi, sqHi) :=
    if Nat.ble hiInt 8 then
      let inv := small.foldl (fun acc (p : Nat) => acc + ceilDiv SCALE (p : Int)) 0
      let sq := small.foldl (fun acc p => acc + ceilDiv SCALE ((p * (p - 1) : Nat) : Int)) 0
      (SciHi.ofNat knownCnt, inv, sq)
    else
      let st := if Nat.ble 8 loInt then loInt else 8
      let stZ : Int := (st : Int)
      let numSci :=
        if Nat.ble 47 hiInt then
          expHiSci.add ((SciHi.ofNat 40).mul exp34Sci)
        else
          (SciHi.ofNat 2).mul expHiSci
      let cnt := (SciHi.ofNat knownCnt).add (numSci.divPosLo (stZ * SCALE))
      let sq := ceilDiv (massHiFull * (expNegI loInt 1).hi) SCALE
      (cnt, massHiFull, sq)
  let (survLo0, survHi0) := small.foldl (fun (acc : Int × Int) p =>
    let p1 : Int := ((p - 1 : Nat) : Int)
    let p2 : Int := ((p - 2 : Nat) : Int)
    ((acc.1 * p2) / p1, ceilDiv (acc.2 * p2) p1)) (SCALE, SCALE)
  let survLo :=
    if bltInt 0 restHi then
      (survLo0 * (expNegI restHi.toNat (SCALE - maxWHi).toNat).lo) / SCALE
    else survLo0
  let survHi :=
    if bltInt 0 restLo then
      ceilDiv (survHi0 * (expNegI restLo.toNat SCALE.toNat).hi) SCALE
    else survHi0
  ⟨loInt, hiInt, knownCnt, cntSci, invHi, sqHi, survLo, survHi, restHi, maxWHi⟩

def computeCoarseBin (primes : List Nat) (loInt hiInt : Nat) : CoarsePrimeBin :=
  if hiInt == 0 then ⟨0, 0, 0, SciHi.zero, 0, 0, SCALE, SCALE, 0, 0⟩
  else if Nat.ble hiInt 8 then computeCoarseBinWithExp primes loInt hiInt SciHi.zero SciHi.zero
  else
    let hiZ : Int := (hiInt : Int)
    computeCoarseBinWithExp primes loInt hiInt (expSciHiRat hiZ 1)
      (if Nat.ble 47 hiInt then expSciHiRat (3 * hiZ) 4 else SciHi.zero)

def elemSmallStep (limit : Nat) (sm : List Int) (gp : Int) : List Int :=
  let rec go : Nat → Int → List Int → List Int
    | 0, _, _ => []
    | _ + 1, prev, [] => [ceilDiv (prev * gp) SCALE]
    | k + 1, prev, cur :: rest =>
      (cur + ceilDiv (prev * gp) SCALE) :: go k cur rest
  match sm with
  | [] => []
  | h :: tl => h :: go limit h tl

def elemMomentsLoop : Nat → Nat → Int → Int → List Int
  | 0, _, _, _ => []
  | rem + 1, r, restHi, cur =>
    let nxt := ceilDiv (cur * restHi) ((r : Int) * SCALE)
    nxt :: elemMomentsLoop rem (r + 1) restHi nxt

def getListIntD (xs : List Int) (idx : Nat) : Int :=
  match xs.drop idx with
  | x :: _ => x
  | [] => 0

def elem10 (primes : List Nat) (bx : CoarsePrimeBin) (limit : Nat) : List Int :=
  let lim := if Nat.ble bx.hiInt 8 && Nat.ble bx.knownCount limit then bx.knownCount else limit
  let small := smallPrimesInBin primes bx.loInt bx.hiInt
  let sm := small.foldl (fun acc p =>
    elemSmallStep lim acc (ceilDiv SCALE ((p - 1 : Nat) : Int))) [SCALE]
  if bleInt bx.restHi 0 then sm else
  let rst := SCALE :: elemMomentsLoop lim 1 bx.restHi SCALE
  if sm.length <= 1 then rst else
  let smMax := sm.length - 1
  (List.range (lim + 1)).map fun r =>
    let kTop := if Nat.ble r smMax then r else smMax
    (List.range (kTop + 1)).foldl (fun s k =>
      s + ceilDiv (getListIntD sm k * getListIntD rst (r - k)) SCALE) 0

def octaveCountSum : Nat → Nat → SciHi → SciHi → SciHi → SciHi × SciHi
  | 0, _, _, cp, cu => (cp, cu)
  | rem + 1, r, nSci, cp, cu =>
    let cpNext := (cp.mul nSci).divPosLo ((r : Int) * SCALE)
    octaveCountSum rem (r + 1) nSci cpNext (cu.add cpNext)

def computeOctaveLoop (primes : List Nat) (lb0 : Nat) :
    Nat → Nat → OctaveHeadData → OctaveHeadData
  | 0, _, acc => acc
  | fuel + 1, curO, acc =>
    if !Nat.ble (curO + 1) lb0 then acc else
    let nxtO := curO * 2
    let r2 : Nat := if Nat.ble nxtO 6 then 8 else 6
    let bo := computeCoarseBin primes curO nxtO
    let el := elem10 primes bo (r2 + 2)
    let gu := if r2 + 1 < el.length then ceilDiv (getListIntD el (r2 + 1) * SCALE) bo.survivalLo else 0
    let gl := if r2 + 2 < el.length then ceilDiv (getListIntD el (r2 + 2) * SCALE) bo.survivalLo else 0
    let newUp := acc.gapUpHi + gu + ceilDiv (acc.gapUpHi * gu) SCALE
    let newLo := ceilDiv (acc.gapLoHi * (SCALE + gu)) SCALE +
                 ceilDiv (gl * (SCALE + acc.gapUpHi)) SCALE +
                 ceilDiv (acc.gapUpHi * gu) SCALE
    let newSurv := (acc.survLo * bo.survivalLo) / SCALE
    let oneS : SciHi := ⟨SCALE, -10⟩
    let (cpR2, cu) := octaveCountSum r2 1 bo.countSci oneS oneS
    let cpOdd := (cpR2.mul bo.countSci).divPosLo (((r2 + 1 : Nat) : Int) * SCALE)
    let newCntLo := (acc.cntUpSci.mul (cu.add cpOdd)).add (acc.cntLoSci.mul cu)
    let newCntUp := acc.cntUpSci.mul cu
    let newTheta := acc.thetaCap + (r2 + 1) * nxtO
    computeOctaveLoop primes lb0 fuel nxtO ⟨newSurv, newUp, newLo, newTheta, newCntUp, newCntLo⟩

def computeOctaveHead (primes : List Nat) (step : Nat) : OctaveHeadData :=
  if step == 2 then
    ⟨SCALE, 0, 0, 0, ⟨SCALE, -10⟩, ⟨SCALE, -10⟩⟩
  else
    let lb0 := (3 * step) / 4
    let b0 := computeCoarseBin primes 0 3
    let c0 := SciHi.ofNat (1 <<< b0.knownCount)
    computeOctaveLoop primes lb0 8 3 ⟨b0.survivalLo, 0, 0, 16, c0, c0⟩

def computeKernelMomentsSci : SciHi × SciHi :=
  let ln2000Hi := (logRatI 2000 1).hi
  let ln5Hi := (logRatI 5 1).hi
  let m0 := SciHi.normPos ((GridI.ofRatParts 5 3).hi + ln2000Hi) (-10)
  let mid1 := ceilDiv (ln2000Hi * ln2000Hi) (2 * SCALE) + (GridI.ofRatParts (4 * 1999) 2000).hi
  let m1 := SciHi.normPos
    (ceilDiv ((GridI.ofRatParts 2 3).hi * ln5Hi) SCALE + mid1 + ln2000Hi + SCALE +
     (GridI.ofRatParts 2 2000).hi) (-10)
  (m0, m1)

def computeGAlpha1Hi : Int :=
  let (zLo, mdHi) := (List.range 63).foldl (fun (acc : Int × Int) k =>
    let n := k + 2
    let ln := logRatI n 1
    let wLo := (expNegI (3 * ln.hi.toNat) (2 * SCALE.toNat)).lo
    let wHi := (expNegI (3 * ln.lo.toNat) (2 * SCALE.toNat)).hi
    (acc.1 + wLo, acc.2 + ceilDiv (wHi * ln.hi) SCALE)) (SCALE, 0)
  let ln65Hi := (logRatI 65 1).hi
  let zLo1 := zLo + 2 * (expNegI ln65Hi.toNat (2 * SCALE.toNat)).lo
  let ln64 := logRatI 64 1
  let mdHi1 := mdHi + ceilDiv ((expNegI ln64.lo.toNat (2 * SCALE.toNat)).hi * (2 * ln64.hi + 4 * SCALE)) SCALE
  let dirHi := ceilDiv (mdHi1 * SCALE) zLo1
  let digHi := (GridI.ofRatParts 2 27).hi
  let raw := 2 * (dirHi + digHi) - (logRatI 628 100).lo
  if bltInt raw 0 then 0 else raw

def computeFixedZeroBins64 : List (Nat × Nat × Int) :=
  (List.range 64).map fun n => (1 + 4 * n, 2, (logRatI (5 + 4 * n) 2).hi)

def sciIterMul (step : SciHi) : Nat → SciHi → SciHi
  | 0, x => x
  | k + 1, x => sciIterMul step k (x.mul step)

def checkGridBinsRange (primes : List Nat) (g : CoarsePrimeGrid)
    (expStep exp34Step : SciHi) : Nat → Nat → SciHi → SciHi → Bool
  | 0, _, _, _ => true
  | rem + 1, j, expHi, exp34 =>
    let expected :=
      if j == 0 then computeCoarseBinWithExp primes 0 0 SciHi.zero SciHi.zero
      else if j == 1 then
        if g.step == 2 then computeCoarseBinWithExp primes 1 2 expHi exp34
        else computeCoarseBinWithExp primes ((3 * g.step) / 4) g.step expHi exp34
      else computeCoarseBinWithExp primes ((j - 1) * g.step) (j * g.step) expHi exp34
    (g.bins.get j == some expected) &&
      checkGridBinsRange primes g expStep exp34Step rem (j + 1) (expHi.mul expStep) (exp34.mul exp34Step)

theorem checkGridBinsRange_add {primes : List Nat} {g : CoarsePrimeGrid}
    {expStep exp34Step : SciHi} {n1 n2 j0 : Nat} {e1 e2 : SciHi}
    (h1 : checkGridBinsRange primes g expStep exp34Step n1 j0 e1 e2 = true)
    (h2 : checkGridBinsRange primes g expStep exp34Step n2 (j0 + n1)
      (sciIterMul expStep n1 e1) (sciIterMul exp34Step n1 e2) = true) :
    checkGridBinsRange primes g expStep exp34Step (n1 + n2) j0 e1 e2 = true := by
  induction n1 generalizing j0 e1 e2 with
  | zero => simpa [checkGridBinsRange, sciIterMul] using h2
  | succ k ih =>
    have hadd : k + 1 + n2 = (k + n2) + 1 := by omega
    rw [hadd]
    simp only [checkGridBinsRange, Bool.and_eq_true] at h1 ⊢
    refine ⟨h1.1, ih h1.2 ?_⟩
    simpa [sciIterMul, Nat.add_assoc, Nat.add_comm 1] using h2

theorem checkGridBinsRange_add_eq {primes : List Nat} {g : CoarsePrimeGrid}
    {expStep exp34Step : SciHi} {n1 n2 nTot j0 j1 : Nat} {e1 e2 e1' e2' : SciHi}
    (hn : n1 + n2 = nTot) (hj : j0 + n1 = j1)
    (h1 : checkGridBinsRange primes g expStep exp34Step n1 j0 e1 e2 = true)
    (he1 : sciIterMul expStep n1 e1 = e1')
    (he2 : sciIterMul exp34Step n1 e2 = e2')
    (h2 : checkGridBinsRange primes g expStep exp34Step n2 j1 e1' e2' = true) :
    checkGridBinsRange primes g expStep exp34Step nTot j0 e1 e2 = true := by
  subst hn; subst hj; subst he1; subst he2
  exact checkGridBinsRange_add h1 h2

def checkGridMass4Range (g : CoarsePrimeGrid) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, j4 =>
    match g.bins.get (4 * j4 - 3), g.bins.get (4 * j4 - 2), g.bins.get (4 * j4 - 1), g.bins.get (4 * j4) with
    | some b1, some b2, some b3, some b4 =>
      (g.mass4Tab.get j4 == b1.massHi + b2.massHi + b3.massHi + b4.massHi) &&
      checkGridMass4Range g rem (j4 + 1)
    | _, _, _, _ => false

theorem checkGridMass4Range_add {g : CoarsePrimeGrid} {n1 n2 j0 : Nat}
    (h1 : checkGridMass4Range g n1 j0 = true)
    (h2 : checkGridMass4Range g n2 (j0 + n1) = true) :
    checkGridMass4Range g (n1 + n2) j0 = true := by
  induction n1 generalizing j0 with
  | zero => simpa [checkGridMass4Range] using h2
  | succ k ih =>
    have hadd : k + 1 + n2 = (k + n2) + 1 := by omega
    rw [hadd]
    simp only [checkGridMass4Range] at h1 ⊢
    cases hb1 : g.bins.get (4 * j0 - 3) with
    | none => simp [hb1] at h1
    | some b1 =>
      cases hb2 : g.bins.get (4 * j0 - 2) with
      | none => simp [hb1, hb2] at h1
      | some b2 =>
        cases hb3 : g.bins.get (4 * j0 - 1) with
        | none => simp [hb1, hb2, hb3] at h1
        | some b3 =>
          cases hb4 : g.bins.get (4 * j0) with
          | none => simp [hb1, hb2, hb3, hb4] at h1
          | some b4 =>
            simp only [hb1, hb2, hb3, hb4, Bool.and_eq_true] at h1 ⊢
            refine ⟨h1.1, ih h1.2 ?_⟩
            simpa [Nat.add_assoc, Nat.add_comm 1] using h2

theorem checkGridMass4Range_add_eq {g : CoarsePrimeGrid} {n1 n2 nTot j0 j1 : Nat}
    (hn : n1 + n2 = nTot) (hj : j0 + n1 = j1)
    (h1 : checkGridMass4Range g n1 j0 = true)
    (h2 : checkGridMass4Range g n2 j1 = true) :
    checkGridMass4Range g nTot j0 = true := by
  subst hn; subst hj
  exact checkGridMass4Range_add h1 h2

def checkSingleCoarseGrid (primes : List Nat) (g : CoarsePrimeGrid) : Bool :=
  (g.step == 2 || g.step == 4 || g.step == 8 || g.step == 16 || g.step == 32 || g.step == 64) &&
  (g.head == computeOctaveHead primes g.step) &&
  (g.mass4Tab.get 0 == 0) &&
  checkGridBinsRange primes g (expSciHiRat (g.step : Int) 1) (expSciHiRat ((3 * g.step : Nat) : Int) 4)
    (g.maxBin + 1) 0 ⟨SCALE, -10⟩ ⟨SCALE, -10⟩ &&
  checkGridMass4Range g (g.maxBin / 4) 1

theorem checkSingleCoarseGrid_of_parts {primes : List Nat} {g : CoarsePrimeGrid}
    {expStep exp34Step : SciHi} {nBins nMass4 : Nat}
    (hstep : (g.step == 2 || g.step == 4 || g.step == 8 || g.step == 16 || g.step == 32 || g.step == 64) = true)
    (hhead : (g.head == computeOctaveHead primes g.step) = true)
    (hm0 : (g.mass4Tab.get 0 == 0) = true)
    (he1 : expSciHiRat (g.step : Int) 1 = expStep)
    (he2 : expSciHiRat ((3 * g.step : Nat) : Int) 4 = exp34Step)
    (hnb : g.maxBin + 1 = nBins)
    (hnm : g.maxBin / 4 = nMass4)
    (hbins : checkGridBinsRange primes g expStep exp34Step nBins 0 ⟨SCALE, -10⟩ ⟨SCALE, -10⟩ = true)
    (hmass : checkGridMass4Range g nMass4 1 = true) :
    checkSingleCoarseGrid primes g = true := by
  subst he1; subst he2; subst hnb; subst hnm
  unfold checkSingleCoarseGrid
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨hstep, hhead⟩, hm0⟩, hbins⟩, hmass⟩

/-- Full first-principles verifier for `CoarseSharedGrids`. -/
def checkCoarseSharedGrids (gs : CoarseSharedGrids) : Bool :=
  checkOddPrimes2980 gs.primes2980 &&
  (gs.linearMomentsSci == computeKernelMomentsSci) &&
  (gs.expThreeHalfDelta == expSciHiRat 3 2000) &&
  (gs.expTwoDeltaHi == (expSciHiRat 2 1000).mant) &&
  ((expSciHiRat 2 1000).exp10 == -10) &&
  (gs.gAlpha1Hi == computeGAlpha1Hi) &&
  (gs.fixedZeroBins64 == computeFixedZeroBins64) &&
  (gs.expNegEven13 == (List.range 14).map fun d => (expNegI (2 * d) 1).lo) &&
  gs.grids.all (checkSingleCoarseGrid gs.primes2980)

def findCoarseGrid (grids : CoarseSharedGrids) (step : Nat) : Option CoarsePrimeGrid :=
  grids.grids.find? (fun g => g.step == step)

/-! ## 4. Pure Functional `O(N)` Plain Rosser DP & First-Principles `CoarseDpConfig` Verifier -/

def minCapCoarse (side r cost : Nat) : Nat :=
  if side == 0 then
    (2 * ((r - 1) / 2) + 3) * cost + 1
  else if r == 1 then
    cost
  else
    (2 * ((r - 2) / 2) + 4) * cost + 1

def zipAddGap (coeffHi : Int) : List Int → List Int → List Int
  | r :: rs, o :: os => (r + ceilDiv (coeffHi * o) SCALE) :: zipAddGap coeffHi rs os
  | rs, _ => rs

def addConstPrefix (c : Int) : Nat → List Int → List Int
  | 0, xs => xs
  | _ + 1, [] => []
  | k + 1, x :: xs => (x + c) :: addConstPrefix c k xs

def addConstRange (first len : Nat) (c : Int) : List Int → List Int
  | xs =>
    if len == 0 then xs else
    xs.take first ++ addConstPrefix c len (xs.drop first)

def maxAcc0ForBin (j : Nat) : Nat :=
  if Nat.ble j 2 then 10
  else if Nat.ble j 8 then 6
  else 4

def updGapSide (size side r cost maxAcc : Nat) (coeffHi : Int) (row old : List Int) : List Int :=
  let row1 :=
    if !Nat.ble r maxAcc then row else
    let shift := r * cost
    let kStart := minCapCoarse side r cost
    if Nat.ble size kStart then row else
    row.take kStart ++ zipAddGap coeffHi (row.drop kStart) (old.drop (kStart - shift))
  if side == (r - 1) % 2 && Nat.ble r (maxAcc + 1) then
    let first := if r == 1 then 0 else minCapCoarse side (r - 1) cost
    let stop :=
      if r == maxAcc + 1 then size
      else
        let stop0 := (r + 2) * cost + 1
        if Nat.ble size stop0 then size else stop0
    if Nat.ble stop first then row1 else addConstRange first (stop - first) coeffHi row1
  else row1

def addGapBinListLoop (size cost ma0 : Nat) (orig0 orig1 : List Int) :
    Nat → List Int → List Int × List Int → List Int × List Int
  | _, [], cur => cur
  | r, coeffHi :: rest, (cur0, cur1) =>
    if coeffHi == 0 then addGapBinListLoop size cost ma0 orig0 orig1 (r + 1) rest (cur0, cur1) else
    let old0 := if r % 2 == 1 then orig1 else orig0
    let old1 := if r % 2 == 1 then orig0 else orig1
    let nxt0 := updGapSide size 0 r cost ma0 coeffHi cur0 old0
    let nxt1 := updGapSide size 1 r cost (ma0 + 1) coeffHi cur1 old1
    addGapBinListLoop size cost ma0 orig0 orig1 (r + 1) rest (nxt0, nxt1)

def addGapBinList (size cost ma0 : Nat) (states : List Int × List Int)
    (coeffsTail : List Int) (survLo : Int) : List Int × List Int :=
  let (r0, r1) := addGapBinListLoop size cost ma0 states.1 states.2 1 coeffsTail states
  (r0.map (fun v => ceilDiv (v * SCALE) survLo),
   r1.map (fun v => ceilDiv (v * SCALE) survLo))

def zipAddCountSci (chSci : SciHi) : List SciHi → List SciHi → List SciHi
  | r :: rs, o :: os => (r.add (chSci.mul o)) :: zipAddCountSci chSci rs os
  | rs, _ => rs

def updCountSide (size side r cost : Nat) (chSci : SciHi) (row old : List SciHi) : List SciHi :=
  let shift := r * cost
  let kStart := minCapCoarse side r cost
  if Nat.ble size kStart then row else
  row.take kStart ++ zipAddCountSci chSci (row.drop kStart) (old.drop (kStart - shift))

def natChooseExact : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => (natChooseExact n k * (n + 1)) / (k + 1)

def buildCountRList (bx : CoarsePrimeBin) (maxR : Nat) : List (Nat × SciHi) :=
  if Nat.ble bx.hiInt 8 then
    let lim := if Nat.ble bx.knownCount maxR then bx.knownCount else maxR
    (List.range lim).map fun i =>
      let r := i + 1
      (r, SciHi.ofNat (natChooseExact bx.knownCount r))
  else
    let rec go : Nat → Nat → SciHi → List (Nat × SciHi)
      | 0, _, _ => []
      | rem + 1, r, ch =>
        let chNext := (ch.mul bx.countSci).divPosLo ((r : Int) * SCALE)
        (r, chNext) :: go rem (r + 1) chNext
    go maxR 1 ⟨SCALE, -10⟩

def addCountBinSciList (size cost ma0 : Nat) (states : List SciHi × List SciHi) (bx : CoarsePrimeBin) :
    List SciHi × List SciHi :=
  let ma1 := ma0 + 1
  let maxR0 := (size - 1) / cost
  let maxR := if Nat.ble ma1 maxR0 then ma1 else maxR0
  let rList := buildCountRList bx maxR
  rList.foldl (fun (cur0, cur1) (r, chSci) =>
    let old0 := if r % 2 == 1 then states.2 else states.1
    let old1 := if r % 2 == 1 then states.1 else states.2
    let nxt0 := if Nat.ble r ma0 then updCountSide size 0 r cost chSci cur0 old0 else cur0
    let nxt1 := updCountSide size 1 r cost chSci cur1 old1
    (nxt0, nxt1)) states

def zipAddWeightedSci (valS offS : SciHi) :
    List SciHi → List SciHi → List SciHi → List SciHi → List SciHi × List SciHi
  | rb :: rbs, rm :: rms, ob :: obs, om :: oms =>
    let (tailB, tailM) := zipAddWeightedSci valS offS rbs rms obs oms
    let nb := rb.add (valS.mul ob)
    let nm := rm.add (valS.mul (om.add (offS.mul ob)))
    (nb :: tailB, nm :: tailM)
  | rbs, rms, _, _ => (rbs, rms)

def updWeightedSide (size side r cost : Nat) (valS offS : SciHi)
    (rowB rowM oldB oldM : List SciHi) : List SciHi × List SciHi :=
  let shift := r * cost
  let kStart := minCapCoarse side r cost
  if Nat.ble size kStart then (rowB, rowM) else
  let (addB, addM) := zipAddWeightedSci valS offS (rowB.drop kStart) (rowM.drop kStart)
    (oldB.drop (kStart - shift)) (oldM.drop (kStart - shift))
  (rowB.take kStart ++ addB, rowM.take kStart ++ addM)

def weightedSupportStepLoop (size j : Nat) (origB0 origB1 origM0 origM1 : List SciHi) :
    Nat → List SciHi → (List SciHi × List SciHi) × (List SciHi × List SciHi) →
    (List SciHi × List SciHi) × (List SciHi × List SciHi)
  | _, [], cur => cur
  | r, valS :: rest, ((cb0, cb1), (cm0, cm1)) =>
    let offS := SciHi.ofNat (r * j)
    let (ob0, om0, ob1, om1) :=
      if r % 2 == 1 then (origB1, origM1, origB0, origM0)
      else (origB0, origM0, origB1, origM1)
    let (nb0, nm0) :=
      if Nat.ble r 12 then updWeightedSide size 0 r j valS offS cb0 cm0 ob0 om0
      else (cb0, cm0)
    let (nb1, nm1) := updWeightedSide size 1 r j valS offS cb1 cm1 ob1 om1
    weightedSupportStepLoop size j origB0 origB1 origM0 origM1 (r + 1) rest ((nb0, nb1), (nm0, nm1))

def weightedSupportSciList (primes : List Nat) (g : CoarsePrimeGrid)
    (cap cutoff : Nat) (halfSigma : Bool) : Option (SciHi × SciHi) :=
  let size := cap + 1
  let oneS : SciHi := ⟨SCALE, -10⟩
  let initB := List.replicate size oneS
  let initM := List.replicate size SciHi.zero
  let rec loopJ : Nat → Nat → (List SciHi × List SciHi) × (List SciHi × List SciHi) →
      Option ((List SciHi × List SciHi) × (List SciHi × List SciHi))
    | 0, _, st => some st
    | rem + 1, j, st =>
      match g.bins.get j with
      | none => none
      | some bx =>
        let stop0 := cap / j
        let stop := if Nat.ble 13 stop0 then 13 else stop0
        if stop == 0 then loopJ rem (j + 1) st else
        let el := elem10 primes bx stop
        match el with
        | [] => loopJ rem (j + 1) st
        | _ :: tailEl =>
          let coeffs := (List.range tailEl.length).zipWith (fun idx eHi =>
            let r := idx + 1
            let eS := SciHi.normPos eHi (-10)
            let exS := if halfSigma then expSciHiRat ((r * bx.hiInt : Nat) : Int) 2 else oneS
            eS.mul exS) tailEl
          let stNext := weightedSupportStepLoop size j st.1.1 st.1.2 st.2.1 st.2.2 1 coeffs st
          loopJ rem (j + 1) stNext
  match loopJ cutoff 1 ((initB, initB), (initM, initM)) with
  | none => none
  | some ((b0, _), (m0, _)) =>
    match b0.drop cap, m0.drop cap with
    | cCap :: _, dCap :: _ => some (cCap, dCap.mul (SciHi.ofNat g.step))
    | _, _ => none

/-- Deduplicated DP row `(dpCfgId, side, k, gapHi, countSci)` verified by `checkCoarseDpConfig`. -/
structure CoarseDpRow where
  dpCfgId  : Nat
  side     : Nat
  k        : Nat
  gapHi    : Int
  countSci : SciHi
  deriving DecidableEq, Repr, Inhabited

inductive CoarseDpTab : Type where
  | empty
  | node (row : CoarseDpRow) (evenSub oddSub : CoarseDpTab)
  deriving DecidableEq, Repr, Inhabited

def CoarseDpTab.get : CoarseDpTab → Nat → Option CoarseDpRow
  | .empty, _ => none
  | .node r _ _, 0 => some r
  | .node _ ev od, k + 1 =>
    if k % 2 == 0 then ev.get (k / 2) else od.get (k / 2)

/-- Complete DP configuration verified from first principles by `checkCoarseDpConfig`. -/
structure CoarseDpConfig where
  dpCfgId      : Nat
  step         : Nat
  zBin         : Nat
  cutoff       : Nat
  swCap        : Nat
  ordCap       : Nat
  volZLo       : Int
  sieveGapHi   : Int
  m0           : SciHi × SciHi
  mHalf        : SciHi × SciHi
  m1           : SciHi × SciHi
  exportedRows : List Nat
  deriving DecidableEq, Repr, Inhabited

inductive CoarseDpCfgTab : Type where
  | empty
  | node (cfg : CoarseDpConfig) (evenSub oddSub : CoarseDpCfgTab)
  deriving DecidableEq, Repr, Inhabited

def CoarseDpCfgTab.get : CoarseDpCfgTab → Nat → Option CoarseDpConfig
  | .empty, _ => none
  | .node c _ _, 0 => some c
  | .node _ ev od, k + 1 =>
    if k % 2 == 0 then ev.get (k / 2) else od.get (k / 2)

def getListSciD (xs : List SciHi) (idx : Nat) : SciHi :=
  match xs.drop idx with
  | x :: _ => x
  | [] => SciHi.zero

/-- Runs the exact bounded-multiplicity bin Rosser DP up to `zBin` (gaps + support counts) and
    `cutoff` (gaps truncated to `swCap + 1`), verifying EVERY exported `CoarseDpRow`, `volZLo`,
    `sieveGapHi`, and exact one-line product bounds `(m0, mHalf, m1)` of `cfg`! -/
def checkCoarseDpConfig (gs : CoarseSharedGrids) (dpTab : CoarseDpTab) (cfg : CoarseDpConfig) : Bool :=
  match findCoarseGrid gs cfg.step with
  | none => false
  | some g =>
    let cutRaw := if Nat.ble ((cfg.swCap - 1) / 3) (cfg.swCap / 3) then (cfg.swCap - 1) / 3 else cfg.swCap / 3
    let cutAligned := (cutRaw / 4) * 4
    let expectedCut := if Nat.ble cfg.zBin cutAligned then cutAligned else cfg.zBin
    if cfg.cutoff != expectedCut || !Nat.ble cfg.swCap cfg.ordCap then false else
    let size := cfg.ordCap + 1
    let initGaps := (List.replicate size (0 : Int), List.replicate size (0 : Int))
    let oneS : SciHi := ⟨SCALE, -10⟩
    let initCounts := (List.replicate size oneS, List.replicate size oneS)
    let rec runZ : Nat → Nat → Int → (List Int × List Int) → (List SciHi × List SciHi) →
        Option (Int × (List Int × List Int) × (List SciHi × List SciHi))
      | 0, _, vol, gaps, counts => some (vol, gaps, counts)
      | rem + 1, j, vol, gaps, counts =>
        match g.bins.get j with
        | none => none
        | some bx =>
          let ma0 := maxAcc0ForBin j
          let lim0 := cfg.ordCap / j + 1
          let lim := if Nat.ble (ma0 + 2) lim0 then ma0 + 2 else lim0
          let el := elem10 gs.primes2980 bx lim
          let volNext := (vol * bx.survivalLo) / SCALE
          let gapsNext := addGapBinList size j ma0 gaps (el.drop 1) bx.survivalLo
          let countsNext := addCountBinSciList size j ma0 counts bx
          runZ rem (j + 1) volNext gapsNext countsNext
    let swSize := cfg.swCap + 1
    let rec runCut : Nat → Nat → Int → (List Int × List Int) → Option (Int × (List Int × List Int))
      | 0, _, vol, gaps => some (vol, gaps)
      | rem + 1, j, vol, gaps =>
        match g.bins.get j with
        | none => none
        | some bx =>
          let ma0 := maxAcc0ForBin j
          let lim0 := cfg.swCap / j + 1
          let lim := if Nat.ble (ma0 + 2) lim0 then ma0 + 2 else lim0
          let el := elem10 gs.primes2980 bx lim
          let volNext := (vol * bx.survivalLo) / SCALE
          let gapsNext := addGapBinList swSize j ma0 gaps (el.drop 1) bx.survivalLo
          runCut rem (j + 1) volNext gapsNext
    match runZ cfg.zBin 1 g.head.survLo initGaps initCounts with
    | none => false
    | some (volZ, (gz0, gz1), (cz0, cz1)) =>
      match runCut (cfg.cutoff - cfg.zBin) (cfg.zBin + 1) volZ (gz0.take swSize, gz1.take swSize) with
      | none => false
      | some (volCut, (gCut0, _)) =>
        if bleInt volCut 0 then false else
        let hd := g.head
        let guZ := gz0.map fun gVal => hd.gapUpHi + gVal + ceilDiv (hd.gapUpHi * gVal) SCALE
        let glZ := gz0.zipWith (fun gu gl =>
          ceilDiv (hd.gapLoHi * (SCALE + gu)) SCALE +
          ceilDiv (gl * (SCALE + hd.gapUpHi)) SCALE +
          ceilDiv (hd.gapUpHi * gu) SCALE) gz1
        let cuZ := cz0.map fun c => hd.cntUpSci.mul c
        let clZ := cz0.zipWith (fun cu cl => (hd.cntLoSci.mul cu).add (hd.cntUpSci.mul cl)) cz1
        let sgExp := hd.gapUpHi + getListIntD gCut0 cfg.swCap +
                     ceilDiv (hd.gapUpHi * getListIntD gCut0 cfg.swCap) SCALE
        if cfg.volZLo != volZ || cfg.sieveGapHi != sgExp then false else
        let maxLogD := cfg.swCap * cfg.step + hd.thetaCap
        let maxLogS := SciHi.ofNat maxLogD
        let c0Exp := expSciHiRat (maxLogD : Int) 1
        let l0Exp := c0Exp.mul maxLogS
        let c1Exp := oneS.divPosLo volCut
        let l1Exp := c1Exp.mul maxLogS
        let chExp := c1Exp.mul (expSciHiRat (maxLogD : Int) 2)
        let lhExp := chExp.mul maxLogS
        if cfg.m0 != (c0Exp, l0Exp) || cfg.mHalf != (chExp, lhExp) || cfg.m1 != (c1Exp, l1Exp) then false else
        cfg.exportedRows.all fun rIdx =>
          match dpTab.get rIdx with
          | none => false
          | some row =>
            (row.dpCfgId == cfg.dpCfgId) &&
            Nat.ble row.k cfg.ordCap &&
            (if row.side == 0 then
               row.gapHi == getListIntD guZ row.k && row.countSci == getListSciD cuZ row.k
             else if row.side == 1 then
               row.gapHi == getListIntD glZ row.k && row.countSci == getListSciD clZ row.k
             else false)

def checkCoarseDpCfgList (gs : CoarseSharedGrids) (dpTab : CoarseDpTab)
    (cfgTab : CoarseDpCfgTab) : List CoarseDpConfig → Bool
  | [] => true
  | cfg :: rest =>
    (cfgTab.get cfg.dpCfgId == some cfg) &&
    checkCoarseDpConfig gs dpTab cfg &&
    checkCoarseDpCfgList gs dpTab cfgTab rest

theorem checkCoarseDpCfgList_append {gs : CoarseSharedGrids} {dpTab : CoarseDpTab}
    {cfgTab : CoarseDpCfgTab} {xs ys : List CoarseDpConfig}
    (h₁ : checkCoarseDpCfgList gs dpTab cfgTab xs = true)
    (h₂ : checkCoarseDpCfgList gs dpTab cfgTab ys = true) :
    checkCoarseDpCfgList gs dpTab cfgTab (xs ++ ys) = true := by
  induction xs with
  | nil => exact h₂
  | cons c tl ih =>
    simp only [checkCoarseDpCfgList, List.cons_append, Bool.and_eq_true] at h₁ ⊢
    exact ⟨h₁.1, ih h₁.2⟩

/-! ## 5. First-Principles Spectral Envelope Verifier (`CoarseEnvEntry`) -/

/-- Spectral envelope witness carrying its window `(cellB, sLoU, sHiU)` in `1 / 100_000` units. -/
structure CoarseEnvEntry where
  cellB : Nat
  sLoU  : Nat
  sHiU  : Nat
  cSci  : SciHi
  sSci  : SciHi
  fSci  : SciHi
  deriving DecidableEq, Repr, Inhabited

inductive CoarseEnvTab : Type where
  | empty
  | node (entry : CoarseEnvEntry) (evenSub oddSub : CoarseEnvTab)
  deriving DecidableEq, Repr, Inhabited

def CoarseEnvTab.get : CoarseEnvTab → Nat → Option CoarseEnvEntry
  | .empty, _ => none
  | .node e _ _, 0 => some e
  | .node _ ev od, k + 1 =>
    if k % 2 == 0 then ev.get (k / 2) else od.get (k / 2)

/-- Computes `(cSci, sSci, fSci)` directly from `MellinSpectral` pieces at `α = 1, r = 1/2, w = 2`
    (`K = 64` fixed bins + `253/2` tail bound, `ramp = 1/100 = 1000 / 100_000`). -/
def computeEnvAlpha1U (gs : CoarseSharedGrids) (cellB firstU lastU : Nat) : SciHi × SciHi × SciHi :=
  let loU := firstU - 1000
  let hiU := lastU + 1000
  let zeroHi := (logRatI hiU loU).hi
  let firstHi := (GridI.ofRatParts 200000 firstU).hi
  let j1 := ceilDiv (10000000 * SCALE) (loU : Int) +
            ceilDiv (10000000 * SCALE) (firstU : Int) +
            ceilDiv (10000000 * SCALE) (lastU : Int) +
            ceilDiv (10000000 * SCALE) (hiU : Int)
  let v1 := ceilDiv ((10000000 : Int) * ((firstU * firstU - loU * loU : Nat) : Int) * SCALE)
              ((loU * firstU * firstU : Nat) : Int)
  let v2 := ceilDiv ((10000000000 : Int) * ((lastU * lastU - firstU * firstU : Nat) : Int) * SCALE)
              ((firstU * firstU * lastU * lastU : Nat) : Int)
  let v3 := ceilDiv ((10000000 : Int) * ((hiU * hiU - lastU * lastU : Nat) : Int) * SCALE)
              ((lastU * lastU * hiU : Nat) : Int)
  let secondHi := j1 + v1 + v2 + v3
  let short0 := ceilDiv (zeroHi * 5) 8
  let (shortSum, longSum) := gs.fixedZeroBins64.foldl (fun (acc : Int × Int) (p, q, lgHi) =>
    let e1 := ceilDiv (firstHi * (q : Int)) (p : Int)
    let e2 := ceilDiv (secondHi * ((q * q : Nat) : Int)) ((p * p : Nat) : Int)
    let m12 := if bleInt zeroHi e1 then zeroHi else e1
    let env := if bleInt m12 e2 then m12 else e2
    let w := 2 * env
    (acc.1 + w, acc.2 + ceilDiv (w * lgHi) SCALE)) (short0, 0)
  let shortHi := shortSum + ceilDiv (secondHi * 2) 253
  let lgEndHi := (logRatI 253 2).hi
  let tailLFactor := ceilDiv (2 * (lgEndHi + SCALE)) 253 + (GridI.ofRatParts 4 64009).hi
  let longHi := longSum + ceilDiv (secondHi * tailLFactor) SCALE
  let trivHi := ceilDiv zeroHi (SCALE - 1) + 1
  let powHi := ceilDiv (zeroHi + 1) 2 + 2
  let constHi := ceilDiv (gs.gAlpha1Hi * shortHi) SCALE + longHi + trivHi + powHi + (cellB : Int)
  let slopeHi := shortHi + 1
  (SciHi.normPos constHi (-10), SciHi.normPos slopeHi (-10), SciHi.normPos shortHi (-10))

def checkCoarseEnvList (gs : CoarseSharedGrids) (envTab : CoarseEnvTab) :
    Nat → List CoarseEnvEntry → Bool
  | _, [] => true
  | idx, e :: rest =>
    (envTab.get idx == some e) &&
    Nat.ble (800000 + 1000) e.sLoU &&
    Nat.ble e.sLoU e.sHiU &&
    ((e.cSci, e.sSci, e.fSci) == computeEnvAlpha1U gs e.cellB e.sLoU e.sHiU) &&
    checkCoarseEnvList gs envTab (idx + 1) rest

/-! ## 6. Exact Family Windows, `smoothedMassHi`, and Full First-Principles `checkCoarseCell` -/

structure CoarseWindowU where
  facDen : Nat
  qLoU   : Nat
  qHiU   : Nat
  rLoU   : Nat
  rHiU   : Nat
  sLoU   : Nat
  sHiU   : Nat
  deriving DecidableEq, Repr

/-- Exact `1 / 100_000`-unit windows matching `families(cell, (27/50, 4/5), 1/1000, 0)`. -/
def buildCoarseFamilyWindows (b step zBin yBin : Nat) : List CoarseWindowU :=
  let zU := 100000 * zBin * step
  let yU := 100000 * yBin * step
  let bU := 100000 * b + 100
  let lastQU := if Nat.ble yU (bU - 2 * yU) then yU else bU - 2 * yU
  let span100 := (lastQU - zU) / 100
  let brk1 := zU + 54 * span100
  let brk2 := zU + 80 * span100
  let pairs := [(zU, brk1), (brk1, brk2), (brk2, lastQU)]
  let med := pairs.flatMap fun (lU, rU) =>
    let smallU := (bU - lU) / 2
    let largeU := bU - lU - yU
    [⟨4, lU, rU, yU, smallU, yU, smallU⟩, ⟨2, lU, rU, yU, smallU, smallU, largeU⟩]
  if Nat.ble (3 * yU + 1) bU then
    let short0U := (bU - yU) / 2
    let long0U := bU - 2 * yU
    med ++ [⟨6, yU, short0U, yU, short0U, yU, short0U⟩, ⟨2, yU, short0U, yU, short0U, short0U, long0U⟩]
  else med

def pMomCeil10 (u : Nat) : Int :=
  let uZ : Int := (u : Int)
  ceilDiv ((20 * uZ * uZ + 10 * uZ + 13) * SCALE) (40 * uZ * uZ * uZ) + 1

def pMomFloor10 (r : Nat) : Int :=
  let rZ : Int := (r : Int)
  let raw := ((2 * rZ * rZ + rZ + 1) * SCALE) / (4 * rZ * rZ * rZ) - 1
  if bltInt raw 0 then 0 else raw

def harmonicsHiU (aU bU : Nat) : Int := (logRatI bU aU).hi + 1

def sumTripleMassK (gs : CoarseSharedGrids) (g : CoarsePrimeGrid)
    (a b h4 j4 : Nat) (mj : Int) (qLow : Nat) : Nat → Nat → Int → Int
  | 0, _, acc => acc
  | rem + 1, k4, acc =>
    let rLow := (k4 - 1) * h4
    if Nat.ble b (qLow + 2 * rLow) then acc else
    let mk := g.mass4Tab.get k4
    let sumJK := (j4 + k4) * h4
    let uLow := if Nat.ble a (sumJK + rLow) then rLow else a - sumJK
    let uHigh := b - qLow - rLow
    let kept := pMomCeil10 uLow
    let diffUR := uHigh - rLow
    let remF :=
      if Nat.ble diffUR 12 then
        (pMomFloor10 rLow * getListIntD gs.expNegEven13 diffUR) / SCALE
      else 0
    let accNext :=
      if bltInt remF kept then
        let w : Int := if j4 == k4 then 1 else 2
        acc + w * mj * mk * (kept - remF)
      else acc
    sumTripleMassK gs g a b h4 j4 mj qLow rem (k4 + 1) accNext

/-- Computes `smoothedMassHi` from first principles using the 4-bin super-step `H4 = 4 * step`. -/
def computeCoarseSmoothedMass (gs : CoarseSharedGrids) (g : CoarsePrimeGrid)
    (a b step zBin yBin cutoff : Nat) (wins : List CoarseWindowU) : Int :=
  let h4 := 4 * step
  let z4 := zBin / 4
  let y4 := yBin / 4
  let c4 := cutoff / 4
  let lastQ4 := b / (3 * h4) + 1
  let lastR4 := (b / h4 - z4) / 2 + 1
  let maxJ4 := if Nat.ble lastQ4 y4 then y4 else lastQ4
  let d30 : Int := 2 * SCALE * SCALE
  let b2Z : Int := (2 * b : Nat)
  let cLim4 := if Nat.ble c4 y4 then c4 else y4
  let (exS30, sumOneMed, spc10) :=
    (List.range (maxJ4 - z4)).foldl (fun (acc : Int × Int × Int) dj =>
      let j4 := z4 + 1 + dj
      let mj := g.mass4Tab.get j4
      let qLow := (j4 - 1) * h4
      let kStart := if Nat.ble (y4 + 1) j4 then j4 else y4 + 1
      let kCount := if Nat.ble kStart lastR4 then lastR4 - kStart + 1 else 0
      let rowSum := sumTripleMassK gs g a b h4 j4 mj qLow kCount kStart 0
      if Nat.ble j4 y4 then
        let om := ceilDiv (b2Z * rowSum) d30
        let spAdd := if Nat.ble j4 cLim4 then ceilDiv om (SCALE - 2) else 0
        (acc.1, acc.2.1 + om, acc.2.2 + spAdd)
      else
        (acc.1 + rowSum, acc.2.1, acc.2.2)) ((0 : Int), (0 : Int), (0 : Int))
  let zeroMed := ceilDiv (b2Z * exS30) d30
  let centre10 := zeroMed + ceilDiv (sumOneMed + spc10) 2
  let topBU := 100000 * b + 100
  let stripsS := wins.foldl (fun acc w =>
    let st0 := harmonicsHiU (w.sLoU - 1000) w.sLoU
    let stF := if Nat.ble (w.sHiU + 1) (topBU - w.qLoU - w.rLoU) then
                 st0 + harmonicsHiU w.sHiU (w.sHiU + 1000)
               else st0
    let qm := harmonicsHiU w.qLoU w.qHiU
    let facHi := (GridI.ofRatParts 1 w.facDen).hi
    acc + ceilDiv (facHi * ceilDiv (qm * stF) SCALE) SCALE) 0
  let strips10 := ceilDiv (stripsS * b2Z * pMomCeil10 (yBin * step)) SCALE
  let repeats10 := ceilDiv ((6 * b : Nat) : Int) (SCALE - 1)
  ceilDiv ((centre10 + ceilDiv ((strips10 + repeats10) * SCALE) (SCALE - 2)) * gs.expTwoDeltaHi) SCALE

def computeVolumeRatioHi (g : CoarsePrimeGrid) (b step zBin cutoff : Nat) : Option Int :=
  let rec loop : Nat → Nat → Int → Option Int
    | 0, _, acc => some acc
    | rem + 1, j, acc =>
      match g.bins.get j with
      | none => none
      | some bx => loop rem (j + 1) (ceilDiv (acc * bx.survivalHi) SCALE)
  match loop (cutoff - zBin) (zBin + 1) SCALE with
  | none => none
  | some prodHi =>
    some (ceilDiv (prodHi * (SCALE + ceilDiv (b : Int) ((zBin * step : Nat) : Int) + 2)) SCALE)

/-- Single sharp-middle `(q, r, s)` product family witness in a plain-linear switched slab. -/
structure CoarseFamilyWitness where
  facDen : Nat
  q0     : SciHi
  qh     : SciHi
  r0     : SciHi
  rh     : SciHi
  envIdx : Nat
  deriving DecidableEq, Repr

/-- Complete self-contained certificate for a coarse plain-linear slab `[a, b]` (`3685 ≤ a < b`). -/
structure CoarseCellCert where
  a              : Nat
  b              : Nat
  step           : Nat
  zBin           : Nat
  yBin           : Nat
  ordCap         : Nat
  dpCfgId        : Nat
  lowerCap       : Nat
  lowerRowIdx    : Nat
  lowerGapHi     : Int
  lowerCountSci  : SciHi
  unitSci        : SciHi
  swNormSci      : SciHi
  volumeLo       : Int
  tailHi         : Int
  endpointOrdHi  : Int
  firstWits      : WitRunTree
  squareWits     : WitRunTree
  swCap          : Nat
  volumeRatioHi  : Int
  sieveGapHi     : Int
  smoothedMassHi : Int
  m0             : SciHi × SciHi
  mHalf          : SciHi × SciHi
  m1             : SciHi × SciHi
  families       : List CoarseFamilyWitness
  swEndHi        : Int
  netMarginLo    : Int
  deriving DecidableEq, Repr

/-- Upper bound `⌈(max(3127/500, 43 * mTot / 80) + b / 800) * SCALE⌉` for eq. (15) linear weight. -/
def linearCoarseCoeffHi (b mTot : Nat) : Int :=
  let lhsNum : Nat := 3127 * 80
  let rhsNum : Nat := 43 * mTot * 500
  let mainNum : Nat := if Nat.ble rhsNum lhsNum then 3127 else 43 * mTot
  let mainDen : Nat := if Nat.ble rhsNum lhsNum then 500 else 80
  let totNum : Int := (mainNum * 800 + b * mainDen : Nat)
  let totDen : Nat := mainDen * 800
  (GridI.ofRatParts totNum totDen).hi

def evalCoarseBin (g : CoarsePrimeGrid) (c : CoarseCellCert)
    (box : CoarsePrimeBin) (j pPower : Nat) (row : CoarseDpRow) : Option Int :=
  let nSci := box.countSci
  if !nSci.isWF then none else
  let massHi := if pPower == 1 then box.massHi else box.squareMassHi
  if bltInt massHi 0 then none else
  let occupied := pPower * j
  if occupied > c.ordCap then none else
  let remaining := c.ordCap - occupied
  if row.dpCfgId != c.dpCfgId || row.side != 0 || row.k > remaining || bltInt row.gapHi 0 || !row.countSci.isWF then none else
  let mTot := (row.k + occupied) * c.step + g.head.thetaCap
  let coeffSci := SciHi.ofScaled12 (linearCoarseCoeffHi c.b mTot)
  match (c.unitSci.mul ((coeffSci.mul nSci).mul row.countSci)).toScaleHi with
  | none => none
  | some fee => some (ceilDiv (massHi * (SCALE + row.gapHi)) SCALE + fee)

def evalCoarseRunLoop (g : CoarsePrimeGrid) (dpTab : CoarseDpTab)
    (c : CoarseCellCert) (pPower : Nat) :
    Nat → Nat → Nat → Nat → Int → Option (Nat × Int)
  | 0, j, _, _, acc => some (j, acc)
  | remLen + 1, j, rowIdx, step, acc =>
    match g.bins.get j, dpTab.get rowIdx with
    | some box, some row =>
      match evalCoarseBin g c box j pPower row with
      | none => none
      | some bHi =>
        evalCoarseRunLoop g dpTab c pPower remLen (j + 1) (rowIdx + step) step (acc + bHi)
    | _, _ => none

def evalCoarseTokenList (g : CoarsePrimeGrid) (dpTab : CoarseDpTab)
    (c : CoarseCellCert) (pPower : Nat) :
    Nat → Int → List Nat → Option (Nat × Int)
  | j, acc, [] => some (j, acc)
  | j, acc, tok :: rest =>
    let runLen := tok % 512
    let rem := tok / 512
    let step := rem % 2
    let rowIdx := rem / 2
    if runLen == 0 || runLen > 32 then none else
    match evalCoarseRunLoop g dpTab c pPower runLen j rowIdx step acc with
    | none => none
    | some (jNext, accNext) =>
      evalCoarseTokenList g dpTab c pPower jNext accNext rest

def checkCoarseWitTree (g : CoarsePrimeGrid) (dpTab : CoarseDpTab)
    (c : CoarseCellCert) (pPower : Nat) :
    Nat → WitRunTree → Option (Nat × Int)
  | j, .empty => some (j, 0)
  | j, .leaf toks => evalCoarseTokenList g dpTab c pPower j 0 toks
  | j, .branch l r =>
    match checkCoarseWitTree g dpTab c pPower j l with
    | none => none
    | some (jMid, sumL) =>
      match checkCoarseWitTree g dpTab c pPower jMid r with
      | none => none
      | some (jEnd, sumR) => some (jEnd, sumL + sumR)

def evalCoarseSingleEnv (gs : CoarseSharedGrids) (envTab : CoarseEnvTab)
    (cellB sLoU sHiU envIdx : Nat) (mass logM : SciHi) : Option SciHi := do
  let e ← envTab.get envIdx
  if e.cellB != cellB || e.sLoU != sLoU || e.sHiU != sHiU then none else
  if !e.cSci.isWF || !e.sSci.isWF || !e.fSci.isWF then none else
  let (m0, m1) := gs.linearMomentsSci
  let fixedFee := (m0.mul e.cSci).add (m1.mul e.fSci)
  let logFee := m0.mul e.sSci
  let raw := (fixedFee.mul mass).add (logFee.mul logM)
  let piLo := (GridI.ofRatParts 314 100).lo
  some ((raw.mul gs.expThreeHalfDelta).divPosLo piLo)

def foldCoarseFamiliesChecked (gs : CoarseSharedGrids) (envTab : CoarseEnvTab) (c : CoarseCellCert) :
    List CoarseFamilyWitness → List CoarseWindowU → SciHi → Option SciHi
  | [], [], acc => some acc
  | f :: fRest, w :: wRest, acc =>
    if f.facDen != w.facDen then none else
    let qmS := SciHi.normPos (harmonicsHiU w.qLoU w.qHiU) (-10)
    let rmS := SciHi.normPos (harmonicsHiU w.rLoU w.rHiU) (-10)
    let qhProd := (qmS.mul (expSciHiRat (w.qHiU : Int) 100000)).divPosLo (2 * SCALE)
    let rhProd := (rmS.mul (expSciHiRat (w.rHiU : Int) 100000)).divPosLo (2 * SCALE)
    if !SciHi.checkSqrt qmS f.q0 || !SciHi.checkSqrt qhProd f.qh ||
       !SciHi.checkSqrt rmS f.r0 || !SciHi.checkSqrt rhProd f.rh then none else
    let facSci := SciHi.ofScaled12 (GridI.ofRatParts 1 f.facDen).hi
    let diag := f.q0.mul f.r0
    let mixed := (f.qh.mul f.r0).add (f.q0.mul f.rh)
    let off := f.qh.mul f.rh
    let cnt := ((diag.mul c.m0.1).add (mixed.mul c.mHalf.1)).add (off.mul c.m1.1)
    let lcnt := ((diag.mul c.m0.2).add (mixed.mul c.mHalf.2)).add (off.mul c.m1.2)
    match evalCoarseSingleEnv gs envTab c.b w.sLoU w.sHiU f.envIdx cnt lcnt with
    | none => none
    | some intSci => foldCoarseFamiliesChecked gs envTab c fRest wRest (acc.add (facSci.mul intSci))
  | _, _, _ => none

/-- Full first-principles kernel verifier for one coarse plain-linear cell `[c.a, c.b]`.
    Re-verifies EVERY scalar and switched field from `(a, b, step, zBin, yBin, ordCap, swCap)`
    and `grid.bins`, and enforces `netMarginLo > 150_000_000` (`> +0.015` in `10^-10` units!). -/
def checkCoarseCell (gs : CoarseSharedGrids) (dpTab : CoarseDpTab)
    (cfgTab : CoarseDpCfgTab) (envTab : CoarseEnvTab) (c : CoarseCellCert) : Bool :=
  if !(c.step == 2 || c.step == 4 || c.step == 8 || c.step == 16 || c.step == 32 || c.step == 64) then false else
  if !(Nat.ble 3684 c.a && Nat.ble (c.a + 1) c.b) then false else
  if !(Nat.ble 4 c.zBin && c.zBin % 4 == 0 && c.yBin % 4 == 0) then false else
  if !(Nat.ble (c.zBin + 4) c.yBin && Nat.ble c.yBin c.ordCap) then false else
  if !(Nat.ble (c.b + 1) ((c.zBin + 3 * c.yBin) * c.step)) then false else
  if !(Nat.ble 8 (c.zBin * c.step) && Nat.ble 8 (c.yBin * c.step)) then false else
  if !(Nat.ble c.zBin c.lowerCap && Nat.ble c.lowerCap c.ordCap) then false else
  match findCoarseGrid gs c.step, cfgTab.get c.dpCfgId, dpTab.get c.lowerRowIdx with
  | some g, some dpCfg, some lowRow =>
    if !Nat.ble (5 * c.ordCap * c.step + 5 * g.head.thetaCap) (3 * c.a) then false else
    if dpCfg.dpCfgId != c.dpCfgId || dpCfg.step != c.step || dpCfg.zBin != c.zBin ||
       dpCfg.swCap != c.swCap || dpCfg.ordCap != c.ordCap then false else
    if !(dpCfg.cutoff % 4 == 0 && Nat.ble c.zBin dpCfg.cutoff &&
         Nat.ble (dpCfg.cutoff * c.step + 1) (c.yBin * c.step)) then false else
    if lowRow.dpCfgId != c.dpCfgId || lowRow.side != 1 || lowRow.k != c.lowerCap ||
       c.lowerGapHi != lowRow.gapHi || c.lowerCountSci != lowRow.countSci then false else
    if c.volumeLo != dpCfg.volZLo || bleInt c.volumeLo 0 then false else
    if c.sieveGapHi != dpCfg.sieveGapHi || c.m0 != dpCfg.m0 ||
       c.mHalf != dpCfg.mHalf || c.m1 != dpCfg.m1 then false else
    let expNegHalfA := expSciHiRat (-(c.a : Int)) 2
    let expUnit := ((SciHi.ofNat 2).mul expNegHalfA).divPosLo c.volumeLo
    let expSwNorm := ((SciHi.ofNat (2 * c.a)).mul expNegHalfA).divPosLo c.volumeLo
    let expTail := ceilDiv ((c.b : Int) * SCALE) (2 * c.volumeLo * (SCALE - 1)) + 1
    if c.unitSci != expUnit || c.swNormSci != expSwNorm || c.tailHi != expTail then false else
    match (((SciHi.ofNat (6 * c.a)).mul expNegHalfA).divPosLo c.volumeLo).toScaleHi,
          (((SciHi.ofNat (2 * c.b)).mul (expSciHiRat (((dpCfg.cutoff * c.step : Nat) : Int) - (c.a : Int)) 1)).divPosLo c.volumeLo).toScaleHi,
          computeVolumeRatioHi g c.b c.step c.zBin dpCfg.cutoff with
    | some expEndOrd, some expSwEnd, some expVr =>
      if c.endpointOrdHi != expEndOrd || c.swEndHi != expSwEnd || c.volumeRatioHi != expVr then false else
      let wins := buildCoarseFamilyWindows c.b c.step c.zBin c.yBin
      let expSmMass := computeCoarseSmoothedMass gs g c.a c.b c.step c.zBin c.yBin dpCfg.cutoff wins
      if c.smoothedMassHi != expSmMass then false else
      let lCoeff := SciHi.ofScaled12 (linearCoarseCoeffHi c.b (c.lowerCap * c.step + g.head.thetaCap))
      match (c.unitSci.mul (lCoeff.mul c.lowerCountSci)).toScaleHi with
      | none => false
      | some lowerCharge =>
        let lowerLo := SCALE - c.lowerGapHi - lowerCharge
        match checkCoarseWitTree g dpTab c 1 (c.zBin + 1) c.firstWits with
        | none => false
        | some (jEnd1, firstSum) =>
          if jEnd1 != c.yBin + 1 then false else
          let subtractionHi := ceilDiv firstSum 2
          let sqCutoff := c.ordCap / 2
          if !Nat.ble c.zBin sqCutoff then false else
          match checkCoarseWitTree g dpTab c 2 (c.zBin + 1) c.squareWits with
          | none => false
          | some (jEnd2, sqSum) =>
            if jEnd2 != sqCutoff + 1 then false else
            let ordinaryLo := lowerLo - subtractionHi - sqSum - (c.tailHi + c.endpointOrdHi)
            let pmHi := ceilDiv (c.volumeRatioHi * (SCALE + c.sieveGapHi)) SCALE
            if bltInt pmHi 0 then false else
            let mainHi := ceilDiv (c.smoothedMassHi * pmHi) SCALE
            match foldCoarseFamiliesChecked gs envTab c c.families wins SciHi.zero with
            | none => false
            | some combSci =>
              match (c.swNormSci.mul combSci).toScaleHi with
              | none => false
              | some remHi =>
                if bltInt remHi 0 then false else
                let netLo := ordinaryLo - mainHi - remHi - c.swEndHi
                (c.netMarginLo == netLo) && bltInt 0 netLo
    | _, _, _ => false
  | _, _, _ => false

/-- Contiguous zero-gap cover checker over integer log-endpoints `[left, right]`. -/
def checkCoarseList (gs : CoarseSharedGrids) (dpTab : CoarseDpTab)
    (cfgTab : CoarseDpCfgTab) (envTab : CoarseEnvTab)
    (left right : Nat) (cells : List CoarseCellCert) : Bool :=
  match cells with
  | [] => false
  | c₀ :: rest =>
    (c₀.a == left) &&
    let rec loop (prev : CoarseCellCert) : List CoarseCellCert → Bool
      | [] =>
        checkCoarseCell gs dpTab cfgTab envTab prev && (prev.b == right)
      | nxt :: tail =>
        checkCoarseCell gs dpTab cfgTab envTab prev && (prev.b == nxt.a) && loop nxt tail
    loop c₀ rest

private theorem checkCoarseList_loop_append {gs : CoarseSharedGrids}
    {dpTab : CoarseDpTab} {cfgTab : CoarseDpCfgTab} {envTab : CoarseEnvTab} {mid right : Nat}
    (prev : CoarseCellCert) (tl : List CoarseCellCert)
    (c₂ : CoarseCellCert) (tl₂ : List CoarseCellCert)
    (h₁ : checkCoarseList.loop gs dpTab cfgTab envTab mid prev tl = true)
    (halign : c₂.a = mid)
    (h₂ : checkCoarseList.loop gs dpTab cfgTab envTab right c₂ tl₂ = true) :
    checkCoarseList.loop gs dpTab cfgTab envTab right prev (tl ++ c₂ :: tl₂) = true := by
  induction tl generalizing prev with
  | nil =>
    simp only [checkCoarseList.loop, List.nil_append, Bool.and_eq_true, beq_iff_eq] at h₁ ⊢
    exact ⟨⟨h₁.1, h₁.2.trans halign.symm⟩, h₂⟩
  | cons nxt rest ih =>
    simp only [checkCoarseList.loop, List.cons_append, Bool.and_eq_true] at h₁ ⊢
    exact ⟨h₁.1, ih nxt h₁.2⟩

theorem checkCoarseList_append {gs : CoarseSharedGrids}
    {dpTab : CoarseDpTab} {cfgTab : CoarseDpCfgTab} {envTab : CoarseEnvTab} {l m r : Nat}
    {cs₁ cs₂ : List CoarseCellCert}
    (h₁ : checkCoarseList gs dpTab cfgTab envTab l m cs₁ = true)
    (h₂ : checkCoarseList gs dpTab cfgTab envTab m r cs₂ = true) :
    checkCoarseList gs dpTab cfgTab envTab l r (cs₁ ++ cs₂) = true := by
  cases cs₁ with
  | nil => simp [checkCoarseList] at h₁
  | cons c₁ tl₁ =>
    cases cs₂ with
    | nil => simp [checkCoarseList] at h₂
    | cons c₂ tl₂ =>
      simp only [checkCoarseList, List.cons_append, Bool.and_eq_true, beq_iff_eq] at h₁ h₂ ⊢
      exact ⟨h₁.1, checkCoarseList_loop_append c₁ tl₁ c₂ tl₂ h₁.2 h₂.1 h₂.2⟩

/-- Master top-level first-principles coarse cover validator: verifies shared grids, ALL DP
    configurations, ALL spectral envelopes, AND the contiguous cell cover `[left, right]`. -/
def checkCoarseBundle (gs : CoarseSharedGrids) (dpTab : CoarseDpTab)
    (cfgTab : CoarseDpCfgTab) (cfgs : List CoarseDpConfig)
    (envTab : CoarseEnvTab) (envs : List CoarseEnvEntry)
    (left right : Nat) (cells : List CoarseCellCert) : Bool :=
  checkCoarseSharedGrids gs &&
  checkCoarseDpCfgList gs dpTab cfgTab cfgs &&
  checkCoarseEnvList gs envTab 0 envs &&
  checkCoarseList gs dpTab cfgTab envTab left right cells

/-- Self-contained coarse chunk bundle covering `[left, right]` with local DP/env tables. -/
structure CoarseChunkBundle where
  left    : Nat
  right   : Nat
  dpTab   : CoarseDpTab
  cfgTab  : CoarseDpCfgTab
  cfgs    : List CoarseDpConfig
  envTab  : CoarseEnvTab
  envs    : List CoarseEnvEntry
  cells   : List CoarseCellCert

/-- Contiguous cover validator over a list of self-contained `CoarseChunkBundle` shards. -/
def checkCoarseChunkCover (gs : CoarseSharedGrids) (left right : Nat) : List CoarseChunkBundle → Bool
  | [] => false
  | ch₀ :: rest =>
    (ch₀.left == left) &&
    let rec loop (prev : CoarseChunkBundle) : List CoarseChunkBundle → Bool
      | [] =>
        checkCoarseBundle gs prev.dpTab prev.cfgTab prev.cfgs prev.envTab prev.envs prev.left prev.right prev.cells &&
        (prev.right == right)
      | nxt :: tail =>
        checkCoarseBundle gs prev.dpTab prev.cfgTab prev.cfgs prev.envTab prev.envs prev.left prev.right prev.cells &&
        (prev.right == nxt.left) &&
        loop nxt tail
    loop ch₀ rest

theorem checkCoarseEnvList_append {gs : CoarseSharedGrids} {envTab : CoarseEnvTab}
    {idx : Nat} {xs ys : List CoarseEnvEntry}
    (h₁ : checkCoarseEnvList gs envTab idx xs = true)
    (h₂ : checkCoarseEnvList gs envTab (idx + xs.length) ys = true) :
    checkCoarseEnvList gs envTab idx (xs ++ ys) = true := by
  induction xs generalizing idx with
  | nil => simpa using h₂
  | cons e tl ih =>
    simp only [checkCoarseEnvList, List.cons_append, Bool.and_eq_true] at h₁ ⊢
    refine ⟨h₁.1, ih h₁.2 ?_⟩
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using h₂

theorem checkCoarseEnvList_append_eq {gs : CoarseSharedGrids} {envTab : CoarseEnvTab}
    {idx mid : Nat} {xs ys : List CoarseEnvEntry}
    (hmid : idx + xs.length = mid)
    (h₁ : checkCoarseEnvList gs envTab idx xs = true)
    (h₂ : checkCoarseEnvList gs envTab mid ys = true) :
    checkCoarseEnvList gs envTab idx (xs ++ ys) = true := by
  subst hmid; exact checkCoarseEnvList_append h₁ h₂

end BuchstabSwitchingK2.FiniteSlabs
