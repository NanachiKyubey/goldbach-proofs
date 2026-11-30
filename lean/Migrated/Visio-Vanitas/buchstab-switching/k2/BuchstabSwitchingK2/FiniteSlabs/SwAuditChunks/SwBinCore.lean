import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwFastCore
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQuadSieveAll
import BuchstabSwitchingK2.FiniteSlabs.PrimeBitmaskSieveCheck
import BuchstabSwitchingK2.FiniteSlabs.PrimeGridMidCheck
import BuchstabSwitchingK2.FiniteSlabs.PrimeGridTailCheck

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs
open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve

def M28N : Nat := 10000000000000000000000000000

def smallMassLo28 (ps : List Nat) : Int :=
  ps.foldl (fun acc p => acc + SW28 / ((p - 1 : Nat) : Int)) 0

def mulSLo28 (a b : Int) : Int := (a * b) / SW28
def mulSHi28 (a b : Int) : Int := ceilDiv (a * b) SW28

/-- Check that every element of `ps` is strictly ascending, odd prime, and in `(exp((j-1)/si), exp(j/si)]`
    using certified `eps16` endpoints (for `u ≤ 19`, `j * (16 / si) ≤ 304`). -/
def checkSmallPrimesInBin (si j : Nat) (ps : List Nat) : Bool :=
  let gsz := 16 / si
  let qLo := (j - 1) * gsz
  let qHi := j * gsz
  let loLim := max 2 (if j ≤ 1 then 2 else eps16 qLo)
  let hiLim := eps16 qHi
  let rec go : Nat → List Nat → Bool
    | _, [] => true
    | prev, p :: rest =>
      Nat.blt prev p && Nat.ble p hiLim && isSmallPrime p && go p rest
  go loLim ps

/-- Aggregate `1/16`-bin summaries `[q0..q1]` using `quadMassHi28Table` on `q ≥ 225` and `allShardSummaries` below. -/
def aggExactQuadRange : Nat → Nat → Nat → Int → Int → Int → (Nat × Int × Int × Int)
  | 0, _, cnt, mHi, sLo, sHi => (cnt, mHi, sLo, sHi)
  | f + 1, q, cnt, mHi, sLo, sHi =>
    let es := allShardSummaries.getD (q - 1) emptySummary
    let mq : Int := if 225 ≤ q then quadMassHi28Table q else es.mHi * 100000000
    aggExactQuadRange f (q + 1) (cnt + es.cnt) (mHi + mq)
      (mulSLo28 sLo (es.sLo * 100000000))
      (mulSHi28 sHi (es.sHi * 100000000))

def checkSwBinExactQuad (si j : Nat) (b : SwBin18) : Bool :=
  let gsz := 16 / si
  let j0 := (j - 1) * gsz + 1
  let (cnt, mHi28, sLo28, sHi28) := aggExactQuadRange gsz j0 0 0 SW28 SW28
  let restCnt : Nat := cnt - b.small.length
  let restMass : Int :=
    if restCnt == 0 then 0
    else
      let rem := mHi28 - smallMassLo28 b.small
      if bltInt rem 0 then 0 else rem
  let rcSci := if restCnt == 0 then SwSci18.zero else SwSci18.ofNat restCnt
  Nat.ble b.small.length cnt &&
  checkSmallPrimesInBin si j b.small &&
  b.exactCount == cnt &&
  b.restCountSci == rcSci &&
  b.restMassHi28 == restMass &&
  b.survLo28 == sLo28 &&
  b.survHi28 == sHi28 &&
  bltInt 0 b.survLo28 && bleInt 0 b.survHi28

def checkSwBinExactQuadRange (si : Nat) (tab : SwBinTab) : Nat → Nat → Bool
  | 0, _ => true
  | f + 1, j => checkSwBinExactQuad si j (tab.get j) && checkSwBinExactQuadRange si tab f (j + 1)

theorem checkSwBinExactQuadRange_add {si : Nat} {tab : SwBinTab} {a b j j' ab : Nat}
    (hj : j' = j + a) (hab : ab = a + b)
    (h1 : checkSwBinExactQuadRange si tab a j = true)
    (h2 : checkSwBinExactQuadRange si tab b j' = true) :
    checkSwBinExactQuadRange si tab ab j = true := by
  subst hj; subst hab
  induction a generalizing j with
  | zero => simpa [checkSwBinExactQuadRange] using h2
  | succ k ih =>
    simp only [Nat.succ_add, checkSwBinExactQuadRange, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, ih h1.2 (by simpa [Nat.add_assoc, Nat.add_comm 1 k] using h2)⟩

theorem checkSwBinExactQuadRange_mem {si : Nat} {tab : SwBinTab} :
    ∀ (f j0 j : Nat),
      checkSwBinExactQuadRange si tab f j0 = true →
      j0 ≤ j → j < j0 + f →
      checkSwBinExactQuad si j (tab.get j) = true
  | 0, _, _, _, h1, h2 => by lia
  | f + 1, j0, j, h, h1, h2 => by
    simp only [checkSwBinExactQuadRange, Bool.and_eq_true] at h
    by_cases heq : j = j0
    · subst heq; exact h.1
    · exact checkSwBinExactQuadRange_mem f (j0 + 1) j h.2 (by lia) (by lia)

/-- Exact 28-digit mid-range GRH bin checker (`19 < u ≤ 110`). -/
def checkSwBinMid28Box (stepInv j mantV em2u em2v omHi em2Hi em2Lo : Nat) (e10V : Int)
    (b : SwBin18) : Bool :=
  let k : Nat := j - 1
  let cntErr20 : Nat :=
    ceilDivN (199 * em2v * (j * j * M20 + k * k * em2Hi)) (5000 * stepInv * stepInv * M20)
  let cMant := ceilDivN (mantV * (omHi + cntErr20) * stepInv) (M20 * k)
  let rcSci := SwSci18.normPos (cMant : Int) (e10V - 20)
  let aNum : Nat := (3 * k + 6 * stepInv) * M20 - (j + 6 * stepInv) * em2Lo
  let errPsi28 : Nat := ceilDivN (199 * em2u * aNum * 100000000) (5000 * stepInv * M20)
  let em2uSq : Nat := em2u * em2u
  let errHiDisc28 : Nat := ceilDivN (8 * stepInv * em2uSq * 100000000) (k * M20)
  let errHi28 : Nat := errPsi28 + errHiDisc28
  let k2 := k * k; let k3 := k2 * k; let k4 := k2 * k2
  let k5 := k4 * k; let k6 := k3 * k3; let k7 := k6 * k
  let mHi28 : Int :=
    (ceilDivN M28N k : Int) - (M28N / (2 * k2) : Int) + (ceilDivN M28N (3 * k3) : Int) -
    (M28N / (4 * k4) : Int) + (ceilDivN M28N (5 * k5) : Int) - (M28N / (6 * k6) : Int) +
    (ceilDivN M28N (7 * k7) : Int) + (errHi28 : Int)
  let errSLo28 : Nat := errHi28 + ceilDivN (3 * em2uSq * 100000000) M20
  let sLo28 : Int := ((k : Int) * ((M28N - errSLo28 : Nat) : Int)) / (j : Int)
  let errNp28 : Nat :=
    ceilDivN (148 * em2u * (M20 - em2Lo) * 100000000) (1000 * M20) +
      ceilDivN ((30 * stepInv + j) * em2uSq * 100000000) (3 * stepInv * M20)
  let errLoDisc28 : Nat := ceilDivN (6 * stepInv * em2uSq * 100000000) (k * M20)
  let errSHi28 : Nat := errPsi28 + errNp28 + errLoDisc28
  let x2Hi28 : Nat := ceilDivN (2 * errSHi28 * errSHi28) (3 * M28N)
  let facHi28 : Nat := M28N + errSHi28 + x2Hi28
  let sHi28 : Int := ceilDiv ((k : Int) * (facHi28 : Int)) (j : Int)
  Nat.ble errSLo28 M28N && Nat.ble (3 * errSHi28) M28N &&
  bltInt 0 sLo28 && bleInt 0 mHi28 && bleInt 0 sHi28 &&
  b == ⟨[], 0, rcSci, mHi28, sLo28, sHi28⟩

def checkSwBinMid28Step (stepInv jStart eHi omHi em2Hi em2Lo : Nat) (tab : SwBinTab)
    (j mant : Nat) (e10 : Int) (em2u : Nat) : Option (Nat × Int × Nat) :=
  let ns := normSci20 (ceilDivN (mant * eHi) M20) e10
  let mantV := ns.1
  let e10V := ns.2
  let em2v := ceilDivN (em2u * em2Hi) M20
  if Nat.blt j jStart then some (mantV, e10V, em2v)
  else if checkSwBinMid28Box stepInv j mantV em2u em2v omHi em2Hi em2Lo e10V (tab.get j) then
    some (mantV, e10V, em2v)
  else none

def checkSwBinMid28Chunk (stepInv jStart eHi omHi em2Hi em2Lo : Nat) (tab : SwBinTab)
    (fuel j mant : Nat) (e10 : Int) (em2u : Nat) : Option (Nat × Int × Nat) :=
  iterTailStep (checkSwBinMid28Step stepInv jStart eHi omHi em2Hi em2Lo tab) fuel j mant e10 em2u

theorem checkSwBinMid28Chunk_add {stepInv jStart eHi omHi em2Hi em2Lo : Nat} {tab : SwBinTab}
    {a b j j' ab m0 m1 m2 u0 u1 u2 : Nat} {e0 e1 e2 : Int}
    (hj : j' = j + a) (hab : ab = a + b)
    (h1 : checkSwBinMid28Chunk stepInv jStart eHi omHi em2Hi em2Lo tab a j m0 e0 u0 = some (m1, e1, u1))
    (h2 : checkSwBinMid28Chunk stepInv jStart eHi omHi em2Hi em2Lo tab b j' m1 e1 u1 = some (m2, e2, u2)) :
    checkSwBinMid28Chunk stepInv jStart eHi omHi em2Hi em2Lo tab ab j m0 e0 u0 = some (m2, e2, u2) := by
  subst hj; subst hab
  exact iterTailStep_add _ a b j m0 m1 e0 e1 u0 u1 (m2, e2, u2) h1 h2

/-- Exact 28-digit tail-range GRH bin checker (`u > 110`). -/
def checkSwBinTail28Box (stepInv j mant qErr qNext omHi : Nat) (e10 : Int) (b : SwBin18) : Bool :=
  let k : Nat := j - 1
  let cMant := ceilDivN (mant * (omHi + qNext) * stepInv) (M20 * k)
  let rcSci := SwSci18.normPos (cMant : Int) (e10 - 20)
  let errHi28 : Nat := ceilDivN (25 * qErr * stepInv * 100000000) (24 * k) + 1
  let errLo28 : Nat := ceilDivN (15 * qErr * stepInv * 100000000) (8 * k) + 1
  let k2 := k * k; let k3 := k2 * k; let k4 := k2 * k2
  let k5 := k4 * k; let k6 := k3 * k3; let k7 := k6 * k
  let mHi28 : Int :=
    (ceilDivN M28N k : Int) - (M28N / (2 * k2) : Int) + (ceilDivN M28N (3 * k3) : Int) -
    (M28N / (4 * k4) : Int) + (ceilDivN M28N (5 * k5) : Int) - (M28N / (6 * k6) : Int) +
    (ceilDivN M28N (7 * k7) : Int) + (errHi28 : Int)
  let sLo28 : Int := ((k : Int) * ((M28N - errHi28 - 2 : Nat) : Int)) / (j : Int)
  let x2Hi28 : Nat := ceilDivN (2 * errLo28 * errLo28) (3 * M28N)
  let sHi28 : Int := ceilDiv ((k : Int) * ((M28N + errLo28 + x2Hi28 : Nat) : Int)) (j : Int)
  Nat.ble (errHi28 + 2) M28N && Nat.ble (3 * errLo28) M28N &&
  bltInt 0 sLo28 && bleInt 0 mHi28 && bleInt 0 sHi28 &&
  b == ⟨[], 0, rcSci, mHi28, sLo28, sHi28⟩

def checkSwBinTail28Step (stepInv jStart eHi omHi em4Hi : Nat) (tab : SwBinTab)
    (j mant : Nat) (e10 : Int) (qErr : Nat) : Option (Nat × Int × Nat) :=
  let ns := normSci20 (ceilDivN (mant * eHi) M20) e10
  let mantV := ns.1
  let e10V := ns.2
  let qNext := ceilDivN (qErr * em4Hi) M20
  if Nat.blt j jStart then some (mantV, e10V, qNext)
  else if checkSwBinTail28Box stepInv j mantV qErr qNext omHi e10V (tab.get j) then
    some (mantV, e10V, qNext)
  else none

def checkSwBinTail28Chunk (stepInv jStart eHi omHi em4Hi : Nat) (tab : SwBinTab)
    (fuel j mant : Nat) (e10 : Int) (qErr : Nat) : Option (Nat × Int × Nat) :=
  iterTailStep (checkSwBinTail28Step stepInv jStart eHi omHi em4Hi tab) fuel j mant e10 qErr

theorem checkSwBinTail28Chunk_add {stepInv jStart eHi omHi em4Hi : Nat} {tab : SwBinTab}
    {a b j j' ab m0 m1 m2 q0 q1 q2 : Nat} {e0 e1 e2 : Int}
    (hj : j' = j + a) (hab : ab = a + b)
    (h1 : checkSwBinTail28Chunk stepInv jStart eHi omHi em4Hi tab a j m0 e0 q0 = some (m1, e1, q1))
    (h2 : checkSwBinTail28Chunk stepInv jStart eHi omHi em4Hi tab b j' m1 e1 q1 = some (m2, e2, q2)) :
    checkSwBinTail28Chunk stepInv jStart eHi omHi em4Hi tab ab j m0 e0 q0 = some (m2, e2, q2) := by
  subst hj; subst hab
  exact iterTailStep_add _ a b j m0 m1 e0 e1 q0 q1 (m2, e2, q2) h1 h2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
