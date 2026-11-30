import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGapTrajCore
import BuchstabSwitchingK2.FiniteSlabs.SwAuditData

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Exponentially tilted SWAR Rosser moment DP (pure `Init`)

Rows `b0 b1 d0 d1` are packed `Nat`s with `MW = 320`-bit lanes holding fixed-point values scaled by
`2^MP = 2^128`. Lane `k` of the tilted rows stores an upper bound for `exp(-β k) * X[k]`, where
`X` is the real moment DP and `β = (4 - sn) / (4 si)`. With this tilt the per-prime factor
`exp(β j)` of bin `j` cancels against the capacity shift `r * j`, so the tilted bin coefficients are
plain elementary symmetric sums (scaled by `2^128`). Every step checks dynamically that all lanes stay
below `2^MH = 2^160` and that every coefficient is below `2^MC = 2^136`, so no lane ever carries.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

/-! ## 1. Lane layout -/

def MW : Nat := 320
def MP : Nat := 128
def MH : Nat := 160
def MC : Nat := 136
def MONE : Nat := 1 <<< 128

/-- `val` repeated in each of `n` lanes. -/
def mRepMask (val : Nat) : Nat → Nat
  | 0 => 0
  | 1 => val
  | n + 1 =>
    let half := (n + 1) / 2
    let m := mRepMask val half
    let dbl := m + (m <<< (MW * half))
    if (n + 1) % 2 == 0 then dbl else dbl + (val <<< (MW * (2 * half)))

def mLaneRaw (x k : Nat) : Nat := (x >>> (MW * k)) % (1 <<< MW)

/-- Lane mask for bits `MH .. MW-1` of each lane. -/
def M_HMASK1 : Nat := ((1 <<< (MW - MH)) - 1) <<< MH
def M_PMASK1 : Nat := (1 <<< MP) - 1
def M_LMASK1 : Nat := (1 <<< (MW - MP)) - 1

def mCheckWF (sz hm x : Nat) : Bool :=
  ((x >>> (MW * sz)) == 0) && ((x &&& hm) == 0)

/-- Precomputed masks for `sz` lanes. -/
structure MMasks where
  sz : Nat
  hm : Nat
  pm : Nat
  lm : Nat
  fm : Nat

def mkMMasks (sz : Nat) : MMasks :=
  ⟨sz, mRepMask M_HMASK1 sz, mRepMask M_PMASK1 sz, mRepMask M_LMASK1 sz, (1 <<< (MW * sz)) - 1⟩

/-- Lanes `k ≥ kStart` receive lane `k - shift` of `old`; other lanes are zero. -/
def mShiftSrc (m : MMasks) (old kStart shift : Nat) : Nat :=
  ((old >>> (MW * (kStart - shift))) <<< (MW * kStart)) &&& m.fm

/-- Lane-wise ceiling division by `2^MP`. -/
def mDivP (m : MMasks) (x : Nat) : Nat :=
  ((x + m.pm) >>> MP) &&& m.lm

/-! ## 2. One same-cost bin step -/

/-- Accumulates the `r`-th coefficient terms; `acc*` are scaled by `2^MP`. -/
def mAccTerms (m : MMasks) (b0 b1 d0 d1 cost : Nat) :
    Nat → List Nat → Nat → Nat → Nat → Nat → Option (Nat × Nat × Nat × Nat)
  | _, [], a0, a1, e0, e1 => some (a0, a1, e0, e1)
  | r, c :: rest, a0, a1, e0, e1 =>
    if c == 0 then mAccTerms m b0 b1 d0 d1 cost (r + 1) rest a0 a1 e0 e1
    else if Nat.ble (1 <<< MC) c then none
    else
      let shift := r * cost
      let k0 := swMinCap 0 r cost
      let k1 := swMinCap 1 r cost
      let ob0 := if r % 2 == 1 then b1 else b0
      let od0 := if r % 2 == 1 then d1 else d0
      let ob1 := if r % 2 == 1 then b0 else b1
      let od1 := if r % 2 == 1 then d0 else d1
      let sb0 := mShiftSrc m ob0 k0 shift
      let sd0 := mShiftSrc m od0 k0 shift
      let sb1 := mShiftSrc m ob1 k1 shift
      let sd1 := mShiftSrc m od1 k1 shift
      let cs := c * shift
      mAccTerms m b0 b1 d0 d1 cost (r + 1) rest
        (a0 + sb0 * c) (a1 + sb1 * c) (e0 + sd0 * c + sb0 * cs) (e1 + sd1 * c + sb1 * cs)

/-- One checked bin step: requires `cost * cs.length < 2^11` and well-formed output rows. -/
def mBinStep (m : MMasks) (cost : Nat) (cs : List Nat) (b0 b1 d0 d1 : Nat) :
    Option (Nat × Nat × Nat × Nat) :=
  if cs.isEmpty then some (b0, b1, d0, d1)
  else if Nat.ble 2048 (cost * cs.length) || Nat.ble 2048 cs.length then none
  else
    match mAccTerms m b0 b1 d0 d1 cost 1 cs (b0 <<< MP) (b1 <<< MP) (d0 <<< MP) (d1 <<< MP) with
    | none => none
    | some (a0, a1, e0, e1) =>
      let n0 := mDivP m a0
      let n1 := mDivP m a1
      let n2 := mDivP m e0
      let n3 := mDivP m e1
      if mCheckWF m.sz m.hm n0 && mCheckWF m.sz m.hm n1 && mCheckWF m.sz m.hm n2 &&
          mCheckWF m.sz m.hm n3 then some (n0, n1, n2, n3)
      else none

/-! ## 3. Fixed-point conversions of `SwSci18` -/

/-- `⌈x.val * 2^128⌉` for `0 ≤ x.mant < 10^19`. -/
def swSciToFix (x : SwSci18) : Nat :=
  if bleInt x.mant 0 then 0
  else
    let mN := x.mant.toNat
    if bleInt 0 x.exp10 then mN * (swPow10Int x.exp10.toNat).toNat * MONE
    else
      let negE := (-x.exp10).toNat
      if Nat.ble negE 60 then ceilDivN (mN * MONE) (swPow10Int negE).toNat
      else 1

/-- `2^(-128) ≤ SW_POW2_128_SCI.val`. -/
def SW_POW2_128_SCI : SwSci18 := ⟨2938735877055718770, -57⟩

/-- Outward `SwSci18` bound for `v * 2^(-128)`. -/
def fixToSwSci18 (v : Nat) : SwSci18 :=
  if v == 0 then SwSci18.zero else (SwSci18.ofNat v).mul SW_POW2_128_SCI

/-! ## 4. Tilted bin coefficients -/

/-- Fixed-point coefficient from an `SW28`-scaled elementary symmetric value. -/
def e28ToFix (e28 : Int) : Nat :=
  if bleInt e28 0 then 0 else ceilDivN (e28.toNat * MONE) BG_SW28

/-- `σ = 0`: tilted binomial-type coefficients `≥ C(cnt, r) * exp(-j r / si)`. -/
def mCoeffCount (cnt : Nat) (eNeg : SwSci18) : Nat → Nat → SwSci18 → List Nat → List Nat
  | 0, _, _, acc => acc.reverse
  | f + 1, r, cur, acc =>
    let nxt := ((cur.mulNat (cnt + 1 - r)).mul eNeg).divNatCeil r
    mCoeffCount cnt eNeg f (r + 1) nxt (swSciToFix nxt :: acc)

/-- `σ = 0`, count known only as an upper bound `cntS`: coefficients `≥ (cntS * eNeg)^r / r!`. -/
def mCoeffPow (cntT : SwSci18) : Nat → Nat → SwSci18 → List Nat → List Nat
  | 0, _, _, acc => acc.reverse
  | f + 1, r, cur, acc =>
    let nxt := (cur.mul cntT).divNatCeil r
    mCoeffPow cntT f (r + 1) nxt (swSciToFix nxt :: acc)

/-- Tilted coefficients `c_1, …, c_rMax` (scaled by `2^128`) of bin `j` at `σ = sn / 4`. -/
def mBinCoeffs (si j cap sn : Nat) (b : SwBin18) : Option (List Nat) :=
  let rMax := cap / j
  if rMax == 0 then some []
  else if sn == 0 then
    let eNeg := expNegHiSci18 j si
    if b.exactCount > 0 then
      some (mCoeffCount b.exactCount eNeg (min b.exactCount rMax) 1 SwSci18.one [])
    else
      let cnt := fastAdd (SwSci18.ofNat b.small.length) b.restCountSci
      if bleInt cnt.mant 0 then some []
      else some (mCoeffPow (cnt.mul eNeg) rMax 1 SwSci18.one [])
  else
    match bgExactElemTail28Checked b.small rMax with
    | none => none
    | some sTail =>
      let rTail := swBinElemCoeffs28 b.restMassHi28 rMax
      some ((bgConvolveElem28 sTail rTail rMax).map e28ToFix)

/-- Skip test matching `runSwMomBin`. -/
def mBinEmpty (b : SwBin18) : Bool :=
  b.small.isEmpty && bleInt b.restMassHi28 0 && b.exactCount == 0 && bleInt b.restCountSci.mant 0

/-! ## 5. Trajectory loop -/

/-- Runs bins `j, j+1, …, j+f-1`. -/
def mMomLoop (si cap sn : Nat) (m : MMasks) :
    Nat → Nat → Nat → Nat → Nat → Nat → Option (Nat × Nat × Nat × Nat)
  | 0, _, b0, b1, d0, d1 => some (b0, b1, d0, d1)
  | f + 1, j, b0, b1, d0, d1 =>
    let b := swBinOf si j
    if mBinEmpty b then mMomLoop si cap sn m f (j + 1) b0 b1 d0 d1
    else
      match mBinCoeffs si j cap sn b with
      | none => none
      | some cs =>
        match mBinStep m j cs b0 b1 d0 d1 with
        | none => none
        | some (n0, n1, n2, n3) => mMomLoop si cap sn m f (j + 1) n0 n1 n2 n3

theorem mMomLoop_add (si cap sn : Nat) (m : MMasks) :
    ∀ (a b j x0 x1 x2 x3 : Nat) (y z : Nat × Nat × Nat × Nat),
      mMomLoop si cap sn m a j x0 x1 x2 x3 = some y →
      mMomLoop si cap sn m b (j + a) y.1 y.2.1 y.2.2.1 y.2.2.2 = some z →
      mMomLoop si cap sn m (a + b) j x0 x1 x2 x3 = some z
  | 0, b, j, x0, x1, x2, x3, y, z, h1, h2 => by
    simp only [mMomLoop, Option.some.injEq] at h1
    subst h1
    simpa using h2
  | a + 1, b, j, x0, x1, x2, x3, y, z, h1, h2 => by
    have hj : j + (a + 1) = j + 1 + a := by lia
    rw [hj] at h2
    rw [Nat.add_right_comm]
    unfold mMomLoop at h1 ⊢
    dsimp only at h1 ⊢
    by_cases he : mBinEmpty (swBinOf si j) = true
    · rw [ite_eq_left he] at h1 ⊢
      exact mMomLoop_add si cap sn m a b (j + 1) x0 x1 x2 x3 y z h1 h2
    · rw [ite_eq_right he] at h1 ⊢
      cases hc : mBinCoeffs si j cap sn (swBinOf si j) with
      | none => rw [hc] at h1; cases h1
      | some cs =>
        rw [hc] at h1
        dsimp only at h1 ⊢
        cases hs : mBinStep m j cs x0 x1 x2 x3 with
        | none => rw [hs] at h1; cases h1
        | some n =>
          rcases n with ⟨n0, n1, n2, n3⟩
          rw [hs] at h1
          dsimp only at h1 ⊢
          exact mMomLoop_add si cap sn m a b (j + 1) n0 n1 n2 n3 y z h1 h2

/-! ## 6. Initial (head-seeded) tilted rows -/

/-- Tilt factor bound `≥ exp(-(4 - sn) / (4 si))`. -/
def mENegStep (si sn : Nat) : SwSci18 :=
  if sn == 4 then SwSci18.one else expNegHiSci18 (4 - sn) (4 * si)

/-- Pure-`Init` copy of `headRowAt`: `rows[k]`, or the last row when `k ≥ rows.length`. -/
def headRowAtI (rows : List (SwSci18 × SwSci18)) (k : Nat) : SwSci18 × SwSci18 :=
  rows.getD k (rows.getLastD (SwSci18.one, SwSci18.zero))

/-- Packs per-lane values `f k cur` (lane `k` at bit `MW * k`, `cur = eStep^k`), checking each
    value is below `2^MH`. -/
def mPackRows (f : Nat → SwSci18 → (Nat × Nat × Nat × Nat)) (eStep : SwSci18) :
    Nat → Nat → SwSci18 → (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat)
  | 0, _, _, acc => some acc
  | n + 1, k, cur, (a0, a1, a2, a3) =>
    let (v0, v1, v2, v3) := f k cur
    if Nat.ble (1 <<< MH) v0 || Nat.ble (1 <<< MH) v1 || Nat.ble (1 <<< MH) v2 ||
        Nat.ble (1 <<< MH) v3 then none
    else
      mPackRows f eStep n (k + 1) (cur.mul eStep)
        (a0 + (v0 <<< (MW * k)), a1 + (v1 <<< (MW * k)),
         a2 + (v2 <<< (MW * k)), a3 + (v3 <<< (MW * k)))

/-- Tilted initial rows on `sz` lanes: `(1, 1, 0, 0)` when `fp = 0`, else the head seed rows. -/
def mInitRows (si fp : Nat) (prim : Bool) (sn sz : Nat) : Option (Nat × Nat × Nat × Nat) :=
  let eStep := mENegStep si sn
  if fp == 0 then
    let f := fun (_ : Nat) (cur : SwSci18) => (swSciToFix cur, swSciToFix cur, 0, 0)
    mPackRows f eStep sz 0 SwSci18.one (0, 0, 0, 0)
  else
    match SwAuditData.getSwHeadSeed si fp prim sn (sz - 1) with
    | none => none
    | some sd =>
      let f := fun (k : Nat) (cur : SwSci18) =>
        let r0 := headRowAtI sd.rows0 k
        let r1 := headRowAtI sd.rows1 k
        (swSciToFix (r0.1.mul cur), swSciToFix (r1.1.mul cur),
         swSciToFix (r0.2.mul cur), swSciToFix (r1.2.mul cur))
      mPackRows f eStep sz 0 SwSci18.one (0, 0, 0, 0)

/-! ## 7. Final per-group check -/

/-- Untilted `(mass, degree)` bounds read off lane `cap` of the final tilted rows `b0`, `d0`. -/
def momEvalAt (si sn cap b0 d0 : Nat) : SwSci18 × SwSci18 :=
  let untilt := if sn == 4 then SwSci18.one else expPosHiSci18 ((4 - sn) * cap) (4 * si)
  ((fixToSwSci18 (mLaneRaw b0 cap)).mul untilt, (fixToSwSci18 (mLaneRaw d0 cap)).mul untilt)

/-- Principal mass lower bound subtracted at `cap` (`SW18` = exactly `1` when there is no head). -/
def momPrincLo (si fp : Nat) (prim : Bool) (sn cap : Nat) : Int :=
  match SwAuditData.getSwHeadSeed si fp prim sn cap with
  | none => SW18
  | some sd => sd.princLo

/-- The moment check for one target `tgt = (count bound, log bound)`. -/
def momCheck (si fp : Nat) (prim : Bool) (sn cap b0 d0 : Nat) (tgt : SciHi × SciHi) : Bool :=
  let v := momEvalAt si sn cap b0 d0
  (v.1.sub18Lo (momPrincLo si fp prim sn cap)).leSciHi tgt.1 && (v.2.divNatCeil si).leSciHi tgt.2

/-- Expands `n` lanes packed at `MH` bits each into the `MW`-bit lane layout. -/
def mUnpack160 (x : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => ((mUnpack160 (x >>> MH) n) <<< MW) ||| (x &&& ((1 <<< MH) - 1))

/-- Concatenates 32-lane chunks packed at `MH` bits per lane. -/
def mUnpackL (l : List Nat) : Nat :=
  l.foldr (fun c acc => (acc <<< (MW * 32)) ||| mUnpack160 c 32) 0

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
