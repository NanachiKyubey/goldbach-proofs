import BuchstabSwitchingK2.FiniteSlabs.SwitchedCertCheck
import BuchstabSwitchingK2.FiniteSlabs.PrimeBitmaskSieveCheck
import BuchstabSwitchingK2.FiniteSlabs.PrimeGridMidCheck
import BuchstabSwitchingK2.FiniteSlabs.PrimeGridTailCheck
import BuchstabSwitchingK2.FiniteSlabs.SharedDataExt

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Fast Pure-Init Switched Audit Core (`SwAuditChunks/SwFastCore.lean`)

Zero-Mathlib (`Init`-only) pure-kernel infrastructure for all switched-side 18-chunk
witness certificates:
1. Braun-tree `SwBinTab` (`O(log N)` lookup, zero `Array` overhead in kernel).
2. Checkpointed `runSwGapDp28.loop` trajectory composition (`runSwGapDp28_loop_add`,
   `runSwGapDp28_step`) + exact small-capacity prefix invariance (`runSwGapDp28_of_big`).
3. Pure-`List` `r`-chunked weighted-moment DP (`fastAdd`, `fastMulNat`, `fastStepR`,
   `runSwMomLoop`) with `O(1)` `pow10Small` lookup and zero `Array`/`forIn`.
4. Exact consecutive-prime `missPrimes` verifier (`checkMissPrimesConsec`).
5. Precomputed 17-choice `EnvTab` single-choice checker (`PrecompChoice`, `checkEnvWithChoice`).
6. Certifiable `SwBin18` range checkers (`checkSwBinMidChunk`, `checkSwBinTailChunk`).
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs
open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve

/-! ## 1. Braun-Tree `SwBinTab` -/

inductive SwBinTab : Type where
  | empty
  | node (b : SwBin18) (ev od : SwBinTab)
  deriving DecidableEq, Repr, Inhabited

def SwBinTab.get : SwBinTab → Nat → SwBin18
  | .empty, _ => ⟨[], 0, SwSci18.zero, 0, SW28, SW28⟩
  | .node b _ _, 0 => b
  | .node _ ev od, k + 1 =>
    if k % 2 == 0 then ev.get (k / 2) else od.get (k / 2)

/-! ## 2. Checkpointed `runSwGapDp28.loop` Composition & Exact Prefix Invariance -/

theorem runSwGapDp28_loop_add (binOf : Nat → SwBin18) (cap : Nat) :
    ∀ (a b j : Nat) (st0 st1 : List Int),
      runSwGapDp28.loop binOf cap (a + b) j st0 st1 =
        let mid := runSwGapDp28.loop binOf cap a j st0 st1
        runSwGapDp28.loop binOf cap b (j + a) mid.1 mid.2
  | 0, b, j, st0, st1 => by
    simp only [Nat.zero_add, Nat.add_zero]
    rfl
  | a + 1, b, j, st0, st1 => by
    rw [Nat.succ_add]
    simp only [runSwGapDp28.loop]
    split
    · rw [runSwGapDp28_loop_add binOf cap a b (j + 1) st0 st1]
      have hja : j + 1 + a = j + (a + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 a]
      rw [hja]
    · rw [runSwGapDp28_loop_add binOf cap a b (j + 1)]
      have hja : j + 1 + a = j + (a + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 a]
      rw [hja]

theorem runSwGapDp28_step {binOf : Nat → SwBin18} {cap c1 c2 : Nat}
    {st1 st2 : List Int × List Int}
    (hle : c1 ≤ c2)
    (h1 : runSwGapDp28.loop binOf cap c1 1
      (List.replicate (cap + 1) 0) (List.replicate (cap + 1) 0) = st1)
    (hstep : runSwGapDp28.loop binOf cap (c2 - c1) (c1 + 1) st1.1 st1.2 = st2) :
    runSwGapDp28.loop binOf cap c2 1
      (List.replicate (cap + 1) 0) (List.replicate (cap + 1) 0) = st2 := by
  have hadd : c1 + (c2 - c1) = c2 := Nat.add_sub_of_le hle
  rw [← hadd, runSwGapDp28_loop_add, h1, Nat.add_comm 1 c1, hstep]

private theorem swUpdGapRow28_go_rev_acc (coeffHi : Int) (kStart shift addFirst addStop : Nat) :
    ∀ (k : Nat) (cs os acc : List Int),
      swUpdGapRow28.go coeffHi kStart shift addFirst addStop k cs os acc =
        acc.reverse ++ swUpdGapRow28.go coeffHi kStart shift addFirst addStop k cs os []
  | _, [], _, acc => by simp [swUpdGapRow28.go]
  | k, cVal :: cs', os, acc => by
    simp only [swUpdGapRow28.go]
    rw [swUpdGapRow28_go_rev_acc coeffHi kStart shift addFirst addStop (k + 1) cs' _ (_ :: acc),
        swUpdGapRow28_go_rev_acc coeffHi kStart shift addFirst addStop (k + 1) cs' _ [_]]
    simp [List.reverse_cons, List.append_assoc]

private theorem swUpdGapRow28_go_length (coeffHi : Int) (kStart shift addFirst addStop : Nat) :
    ∀ (k : Nat) (cs os acc : List Int),
      (swUpdGapRow28.go coeffHi kStart shift addFirst addStop k cs os acc).length =
        acc.length + cs.length
  | _, [], _, acc => by simp [swUpdGapRow28.go]
  | k, _ :: cs', os, acc => by
    simp only [swUpdGapRow28.go]
    rw [swUpdGapRow28_go_length coeffHi kStart shift addFirst addStop (k + 1) cs' _ (_ :: acc)]
    simp only [List.length_cons]
    rw [Nat.add_assoc, Nat.add_comm 1 cs'.length, ← Nat.add_assoc]

theorem swUpdGapRow28_length (coeffHi : Int) (kStart shift addFirst addStop : Nat)
    (cur old : List Int) :
    (swUpdGapRow28 coeffHi kStart shift addFirst addStop cur old).length = cur.length := by
  unfold swUpdGapRow28
  rw [swUpdGapRow28_go_length, List.length_nil, Nat.zero_add]

private theorem swUpdGapRow28_go_take (coeffHi : Int) (kStart shift addFirst addStop₁ addStop₂ : Nat)
    (hsh : shift ≤ kStart) :
    ∀ (m k : Nat) (cs os : List Int),
      (∀ i, k ≤ i → i < k + m → (i < addStop₁ ↔ i < addStop₂)) →
      (swUpdGapRow28.go coeffHi kStart shift addFirst addStop₁ k cs os []).take m =
        swUpdGapRow28.go coeffHi kStart shift addFirst addStop₂ k (cs.take m)
          (if k < shift then os.take (k + m - shift) else os.take m) []
  | 0, _, _, _, _ => by simp [swUpdGapRow28.go]
  | m + 1, _, [], _, _ => by simp [swUpdGapRow28.go]
  | m + 1, k, cVal :: cs', os, hstop => by
    simp only [List.take_succ_cons, swUpdGapRow28.go]
    rw [swUpdGapRow28_go_rev_acc coeffHi kStart shift addFirst addStop₁ (k + 1) cs' _ [_],
        swUpdGapRow28_go_rev_acc coeffHi kStart shift addFirst addStop₂ (k + 1) (cs'.take m) _ [_]]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
               List.take_succ_cons]
    have hstop0 : (k < addStop₁) = (k < addStop₂) := propext (hstop k (Nat.le_refl k) (by lia))
    have hstopB : decide (k < addStop₁) = decide (k < addStop₂) := by
      by_cases h1 : k < addStop₁
      · have h2 : k < addStop₂ := hstop0 ▸ h1
        simp [h1, h2]
      · have h2 : ¬ k < addStop₂ := hstop0 ▸ h1
        simp [h1, h2]
    have hhead :
        (if kStart ≤ k then match os with | [] => cVal | oVal :: _ => cVal + mulHi28 coeffHi oVal else cVal) =
        (if kStart ≤ k then
          match (if k < shift then os.take (k + (m + 1) - shift) else os.take (m + 1)) with
          | [] => cVal | oVal :: _ => cVal + mulHi28 coeffHi oVal
         else cVal) := by
      by_cases hk : kStart ≤ k
      · have hns : ¬ k < shift := by lia
        simp only [hk, hns, ↓reduceIte]
        cases os with
        | nil => rfl
        | cons o os' => simp [List.take_succ_cons]
      · simp [hk]
    congr 1
    · rw [hstopB]
      by_cases hcond : (decide (addFirst ≤ k) && decide (k < addStop₂)) = true
      · simp only [hcond, ↓reduceIte]; exact congrArg (· + coeffHi) hhead
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]; exact hhead
    · have ih := swUpdGapRow28_go_take coeffHi kStart shift addFirst addStop₁ addStop₂ hsh
        m (k + 1) cs' (if k < shift then os else os.drop 1)
        (fun i hi1 hi2 => hstop i (by lia) (by lia))
      rw [ih]
      congr 1
      by_cases hks : k < shift
      · simp only [hks, ↓reduceIte]
        by_cases hks1 : k + 1 < shift
        · simp only [hks1, ↓reduceIte]
          have heq : k + 1 + m - shift = k + (m + 1) - shift := by lia
          rw [heq]
        · simp only [hks1, ↓reduceIte]
          have heq : k + (m + 1) - shift = m := by lia
          rw [heq]
      · have hns1 : ¬ k + 1 < shift := by lia
        simp only [hks, hns1, ↓reduceIte]
        cases os with
        | nil => simp
        | cons _ os' => simp [List.take_succ_cons]

theorem swUpdGapRow28_take {coeffHi : Int} {kStart shift addFirst addStop₁ addStop₂ m : Nat}
    (hsh : shift ≤ kStart)
    (hstop : ∀ i, i < m → (i < addStop₁ ↔ i < addStop₂))
    (cur old : List Int) :
    (swUpdGapRow28 coeffHi kStart shift addFirst addStop₁ cur old).take m =
      swUpdGapRow28 coeffHi kStart shift addFirst addStop₂ (cur.take m) (old.take m) := by
  unfold swUpdGapRow28
  rw [swUpdGapRow28_go_take coeffHi kStart shift addFirst addStop₁ addStop₂ hsh m 0 cur old
    (fun i _ hi => hstop i (by lia))]
  by_cases hs0 : 0 < shift
  · simp only [hs0, ↓reduceIte]
    have hsub : 0 + m - shift ≤ m := by lia
    have htake : (old.take m).take (0 + m - shift) = old.take (0 + m - shift) := by
      rw [List.take_take, Nat.min_eq_left hsub]
    -- Wait: RHS has `old.take m`, whereas LHS has `old.take (0 + m - shift)`.
    -- Apply `swUpdGapRow28_go_take` on RHS with `m`!
    have hrhs := swUpdGapRow28_go_take coeffHi kStart shift addFirst addStop₂ addStop₂ hsh m 0
      (cur.take m) (old.take m) (fun _ _ _ => Iff.rfl)
    have hlen : (swUpdGapRow28.go coeffHi kStart shift addFirst addStop₂ 0 (cur.take m) (old.take m) []).length ≤ m := by
      rw [swUpdGapRow28_go_length, List.length_nil, Nat.zero_add, List.length_take]
      exact Nat.min_le_left _ _
    rw [List.take_of_length_le hlen] at hrhs
    rw [hrhs, List.take_take, Nat.min_self]
    simp only [hs0, ↓reduceIte, htake]
  · simp only [hs0, ↓reduceIte]

private theorem swUpdGapRow28_go_noop (coeffHi : Int) (kStart shift addFirst addStop : Nat) :
    ∀ (k : Nat) (cs os : List Int),
      k + cs.length ≤ kStart → k + cs.length ≤ addFirst →
      swUpdGapRow28.go coeffHi kStart shift addFirst addStop k cs os [] = cs
  | _, [], _, _, _ => rfl
  | k, cVal :: cs', os, hk1, hk2 => by
    simp only [List.length_cons] at hk1 hk2
    simp only [swUpdGapRow28.go]
    have hnk : ¬ kStart ≤ k := by lia
    have hnf : ¬ addFirst ≤ k := by lia
    simp only [hnk, hnf, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [swUpdGapRow28_go_rev_acc coeffHi kStart shift addFirst addStop (k + 1) cs' _ [cVal]]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
    congr 1
    exact swUpdGapRow28_go_noop coeffHi kStart shift addFirst addStop (k + 1) cs' _ (by lia) (by lia)

theorem swUpdGapRow28_take_noop {coeffHi : Int} {kStart shift addFirst addStop m : Nat}
    (hsh : shift ≤ kStart) (hk : m ≤ kStart) (hf : m ≤ addFirst)
    (cur old : List Int) :
    (swUpdGapRow28 coeffHi kStart shift addFirst addStop cur old).take m = cur.take m := by
  rw [swUpdGapRow28_take hsh (addStop₂ := addStop) (fun _ _ => Iff.rfl)]
  unfold swUpdGapRow28
  exact swUpdGapRow28_go_noop coeffHi kStart shift addFirst addStop 0 (cur.take m) (old.take m)
    (by rw [List.length_take]; lia) (by rw [List.length_take]; lia)

/-! ## 3. Fast `SwSci18` Ops & Pure-`List` `r`-Chunked Weighted-Moment DP -/

def pow10Small : Nat → Int
  | 0 => 1 | 1 => 10 | 2 => 100 | 3 => 1000 | 4 => 10000
  | 5 => 100000 | 6 => 1000000 | 7 => 10000000 | 8 => 100000000
  | 9 => 1000000000 | 10 => 10000000000 | 11 => 100000000000 | 12 => 1000000000000
  | 13 => 10000000000000 | 14 => 100000000000000 | 15 => 1000000000000000 | 16 => 10000000000000000
  | 17 => 100000000000000000 | 18 => 1000000000000000000 | 19 => 10000000000000000000
  | 20 => 100000000000000000000 | 21 => 1000000000000000000000 | 22 => 10000000000000000000000
  | _ => 10000000000000000000000

def fastAddOrdered (am ae bm be : Int) : SwSci18 :=
  let diff := ae - be
  if bltInt 22 diff && bleInt bm SWSCI18_HI then
    let s := am + 1
    if bleInt SWSCI18_HI s then ⟨ceilDiv s 10, ae + 1⟩ else ⟨s, ae⟩
  else if bltInt 22 diff then
    SwSci18.addOrdered am ae bm be
  else
    let p10 := pow10Small diff.toNat
    let s := am + ceilDiv bm p10
    if bleInt SWSCI18_HI s then ⟨ceilDiv s 10, ae + 1⟩ else ⟨s, ae⟩

def fastAdd (a b : SwSci18) : SwSci18 :=
  if a.mant == 0 then b
  else if b.mant == 0 then a
  else if bleInt b.exp10 a.exp10 then fastAddOrdered a.mant a.exp10 b.mant b.exp10
  else fastAddOrdered b.mant b.exp10 a.mant a.exp10

def fastMulNat (c : Nat) (a : SwSci18) : SwSci18 :=
  if c == 0 || a.mant == 0 then SwSci18.zero
  else
    let m := (c : Int) * a.mant
    if bltInt m SWSCI18_HI then ⟨m, a.exp10⟩
    else if bltInt m 100000000000000000000 then ⟨ceilDiv m 10, a.exp10 + 1⟩
    else if bltInt m 1000000000000000000000 then ⟨ceilDiv m 100, a.exp10 + 2⟩
    else if bltInt m 10000000000000000000000 then ⟨ceilDiv m 1000, a.exp10 + 3⟩
    else if bltInt m 100000000000000000000000 then ⟨ceilDiv m 10000, a.exp10 + 4⟩
    else SwSci18.normPos m a.exp10

def fastUpdRow (coeff : SwSci18) (kStart shift : Nat)
    (curB curD oldB oldD : List SwSci18) : List SwSci18 × List SwSci18 :=
  let rec go (k : Nat) (cBs cDs oBs oDs aB aD : List SwSci18) : List SwSci18 × List SwSci18 :=
    match cBs, cDs with
    | cb :: cBs', cd :: cDs' =>
      let oBs' := if k < shift then oBs else oBs.drop 1
      let oDs' := if k < shift then oDs else oDs.drop 1
      if kStart ≤ k then
        match oBs, oDs with
        | ob :: _, od :: _ =>
          let addB := coeff.mul ob
          let addD := coeff.mul (fastAdd od (fastMulNat shift ob))
          go (k + 1) cBs' cDs' oBs' oDs' (fastAdd cb addB :: aB) (fastAdd cd addD :: aD)
        | _, _ => go (k + 1) cBs' cDs' oBs' oDs' (cb :: aB) (cd :: aD)
      else go (k + 1) cBs' cDs' oBs' oDs' (cb :: aB) (cd :: aD)
    | _, _ => (aB.reverse, aD.reverse)
  go 0 curB curD oldB oldD [] []

def fastStepR (oldB0 oldB1 oldD0 oldD1 : List SwSci18) (cost : Nat) :
    Nat → List SwSci18 → List SwSci18 → List SwSci18 → List SwSci18 → List SwSci18 →
    (List SwSci18 × List SwSci18) × (List SwSci18 × List SwSci18)
  | _, [], cb0, cb1, cd0, cd1 => ((cb0, cb1), (cd0, cd1))
  | r, coeff :: rest, cb0, cb1, cd0, cd1 =>
    let shift := r * cost
    let k0 := swMinCap 0 r cost
    let k1 := swMinCap 1 r cost
    let ob0 := if r % 2 == 1 then oldB1 else oldB0
    let od0 := if r % 2 == 1 then oldD1 else oldD0
    let ob1 := if r % 2 == 1 then oldB0 else oldB1
    let od1 := if r % 2 == 1 then oldD0 else oldD1
    let u0 := fastUpdRow coeff k0 shift cb0 cd0 ob0 od0
    let u1 := fastUpdRow coeff k1 shift cb1 cd1 ob1 od1
    fastStepR oldB0 oldB1 oldD0 oldD1 cost (r + 1) rest u0.1 u1.1 u0.2 u1.2

theorem fastStepR_append (oldB0 oldB1 oldD0 oldD1 : List SwSci18) (cost : Nat) :
    ∀ (r : Nat) (l₁ l₂ : List SwSci18) (cb0 cb1 cd0 cd1 : List SwSci18),
      fastStepR oldB0 oldB1 oldD0 oldD1 cost r (l₁ ++ l₂) cb0 cb1 cd0 cd1 =
        let mid := fastStepR oldB0 oldB1 oldD0 oldD1 cost r l₁ cb0 cb1 cd0 cd1
        fastStepR oldB0 oldB1 oldD0 oldD1 cost (r + l₁.length) l₂ mid.1.1 mid.1.2 mid.2.1 mid.2.2
  | r, [], l₂, cb0, cb1, cd0, cd1 => by
    simp only [List.nil_append, List.length_nil, Nat.add_zero, fastStepR]
  | r, coeff :: rest, l₂, cb0, cb1, cd0, cd1 => by
    simp only [List.cons_append, List.length_cons, fastStepR]
    rw [fastStepR_append oldB0 oldB1 oldD0 oldD1 cost (r + 1) rest l₂]
    have hr : r + 1 + rest.length = r + (rest.length + 1) := by
      rw [Nat.add_assoc, Nat.add_comm 1 rest.length]
    rw [hr]

def convolveElem28List (smallTail restTail : List Int) (rMax : Nat) : List Int :=
  if rMax == 0 then []
  else if smallTail.isEmpty then restTail.take rMax
  else if restTail.isEmpty then smallTail.take rMax
  else convolveElem28 smallTail restTail rMax

def fastWeightedCoeffs (j cap sigmaNum : Nat) (b : SwBin18) (expJ : SwSci18) : List SwSci18 :=
  let rMax := cap / j
  if rMax == 0 then []
  else if sigmaNum == 0 then
    if b.exactCount > 0 then exactCombCoeffs b.exactCount rMax
    else
      let cnt := fastAdd (SwSci18.ofNat b.small.length) b.restCountSci
      if bleInt cnt.mant 0 then []
      else if bleInt (-25) cnt.exp10 && bleInt cnt.exp10 0 then
        let cNat := (ceilDiv cnt.mant (pow10Small (-cnt.exp10).toNat)).toNat
        exactCombCoeffs cNat rMax
      else
        let rec go : Nat → Nat → SwSci18 → List SwSci18 → List SwSci18
          | 0, _, _, acc => acc.reverse
          | f + 1, r, cur, acc =>
            let nxt := (cur.mul cnt).divNatCeil r
            go f (r + 1) nxt (nxt :: acc)
        go rMax 1 SwSci18.one []
  else
    let sTail := exactElemTail28 b.small rMax
    let rTail := swBinElemCoeffs28 b.restMassHi28 rMax
    let coeffs := convolveElem28List sTail rTail rMax
    if sigmaNum == 4 then
      coeffs.map fun e28 => SwSci18.normPos e28 (-28)
    else
      let rec mulPow : List Int → SwSci18 → List SwSci18 → List SwSci18
        | [], _, acc => acc.reverse
        | e28 :: rest, pExp, acc =>
          mulPow rest (pExp.mul expJ) ((SwSci18.normPos e28 (-28)).mul pExp :: acc)
      mulPow coeffs expJ []

abbrev MomState := ((List SwSci18 × List SwSci18) × (List SwSci18 × List SwSci18))

def runSwMomBin (binOf : Nat → SwBin18) (cap sn j : Nat) (curExp : SwSci18) (st : MomState) : MomState :=
  let b := binOf j
  if b.small.isEmpty && bleInt b.restMassHi28 0 && b.exactCount == 0 && bleInt b.restCountSci.mant 0 then
    st
  else
    let cs := fastWeightedCoeffs j cap sn b curExp
    fastStepR st.1.1 st.1.2 st.2.1 st.2.2 j 1 cs st.1.1 st.1.2 st.2.1 st.2.2

def runSwMomLoop (binOf : Nat → SwBin18) (cap sn : Nat) (stepExp : SwSci18) :
    Nat → Nat → SwSci18 → MomState → SwSci18 × MomState
  | 0, _, curExp, st => (curExp, st)
  | f + 1, j, curExp, st =>
    let st' := runSwMomBin binOf cap sn j curExp st
    runSwMomLoop binOf cap sn stepExp f (j + 1) (curExp.mul stepExp) st'

theorem runSwMomLoop_add (binOf : Nat → SwBin18) (cap sn : Nat) (stepExp : SwSci18) :
    ∀ (a b j : Nat) (curExp : SwSci18) (st : MomState),
      runSwMomLoop binOf cap sn stepExp (a + b) j curExp st =
        let mid := runSwMomLoop binOf cap sn stepExp a j curExp st
        runSwMomLoop binOf cap sn stepExp b (j + a) mid.1 mid.2
  | 0, b, j, curExp, st => by
    simp only [Nat.zero_add, Nat.add_zero]
    rfl
  | a + 1, b, j, curExp, st => by
    rw [Nat.succ_add]
    simp only [runSwMomLoop]
    rw [runSwMomLoop_add binOf cap sn stepExp a b (j + 1)]
    have hja : j + 1 + a = j + (a + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 a]
    rw [hja]

theorem runSwMomLoop_one (binOf : Nat → SwBin18) (cap sn : Nat) (stepExp : SwSci18)
    (j : Nat) (curExp : SwSci18) (st : MomState) :
    runSwMomLoop binOf cap sn stepExp 1 j curExp st =
      (curExp.mul stepExp, runSwMomBin binOf cap sn j curExp st) := rfl

/-! ## 4. Exact Consecutive-Prime `missPrimes` Verifier (`checkMissPrimesConsec`) -/

/-- Pure-Init verifier certifying `hMissConsec`: every odd prime `q` with
    `exp(c.zBin / c.stepInv) < q < mps.getLast!` lies in `mps.dropLast`. -/
def checkMissPrimesConsec (c : FiniteCellCert) (mps : List Nat) : Bool :=
  match mps with
  | [] => true
  | p0 :: _ =>
    let loFloor := expFloorNatLo c.zBin c.stepInv
    let pLast := mps.getLastD 0
    if pLast ≤ loFloor then false
    else
      let rec scanOdd (fuel q : Nat) (rem : List Nat) : Bool :=
        match fuel with
        | 0 => false
        | f + 1 =>
          if pLast ≤ q then
            match rem with
            | [pL] => pL == pLast && isSmallPrime pLast
            | _ => false
          else if isSmallPrime q then
            match rem with
            | p :: rest => if p == q then scanOdd f (q + 2) rest else false
            | [] => false
          else scanOdd f (q + 2) rem
      let start := if loFloor < 2 then 3 else if loFloor % 2 == 0 then loFloor + 1 else loFloor + 2
      Nat.ble start p0 && scanOdd ((pLast - start) / 2 + 2) start mps

/-! ## 5. Single-Choice Precomputed `EnvTab` Verifier -/

abbrev EnvWin := RatQ × RatQ × RatQ × RatQ × RatQ

structure PrecompChoice where
  alpha       : RatQ
  radius      : RatQ
  width       : RatQ
  zkMode      : Nat
  gAlpha18    : Int
  short0Mul18 : Int
  fixedRows   : List (Nat × Nat × Int)
  wideRows    : List (Nat × Nat × Int × RatQ)
  endQ        : RatQ
  multQ       : RatQ
  halfW       : RatQ
  deriving DecidableEq, Repr

def checkEnvWithChoice (ch : PrecompChoice) (w : EnvWin) (e : SciHi × SciHi × SciHi) : Bool :=
  let bCell := w.1
  let a := w.2.1
  let b := w.2.2.1
  let wLo := w.2.2.2.1
  let wHi := w.2.2.2.2
  if !wLo.isPos || !wHi.isPos || !RatQ.le ⟨8, 1⟩ (a.sub wLo) || !RatQ.le a b then false
  else
    let lo := a.sub wLo
    let hi := b.add wHi
    let zero18 := windowIntegralHi18 a b wLo wHi
    let first18 := ((RatQ.ofNat 2).div a).to18Hi
    let invLo := (RatQ.ofNat 1).div lo
    let invA := (RatQ.ofNat 1).div a
    let invB := (RatQ.ofNat 1).div b
    let invHi := (RatQ.ofNat 1).div hi
    let jumps := ((invLo.add invA).div wLo).add ((invB.add invHi).div wHi)
    let var1 := (lo.mul ((invLo.mul invLo).sub (invA.mul invA))).div wLo
    let var2 := (invA.mul invA).sub (invB.mul invB)
    let var3 := (hi.mul ((invB.mul invB).sub (invHi.mul invHi))).div wHi
    let secondQ := jumps.add ((var1.add var2).add var3)
    let second18 := secondQ.to18Hi
    let epMass := [((RatQ.ofNat 1).div (wLo.mul lo)).to18Hi, (invLo.sub invA).to18Hi,
                   (invA.sub invB).to18Hi, (invB.sub invHi).to18Hi]
    let epVar := [(invLo.div (wLo.mul lo)).to18Hi, ((RatQ.ofNat 2).mul (invLo.div (wLo.mul lo))).to18Hi,
                  ((RatQ.ofNat 2).mul (invA.mul invA)).to18Hi,
                  ((RatQ.ofNat 2).mul (hi.div (wHi.mul (b.mul b)))).to18Hi]
    let eHalfLo := expNegHi18 lo.num.toNat (2 * lo.den)
    let eTwoLo := expNegHi18 (2 * lo.num.toNat) lo.den
    let trivial18 := if bleInt SW18 eTwoLo then SW18 else mulHi18 zero18 (divHi18 eHalfLo (SW18 - eTwoLo))
    let powers18 := ceilDiv (harmonicsHi18 (lo.div (RatQ.ofNat 2)) (hi.div (RatQ.ofNat 2))) 2 +
      higherPrimePowerFeeHi18 lo
    let omit18 := divHi18 eHalfLo lo.to18Lo
    let bOmit18 := mulHi18 bCell.to18Hi omit18
    let sumPair : Int × Int :=
      if ch.zkMode == 0 then
        let s0 := mulHi18 zero18 ch.short0Mul18
        ch.fixedRows.foldl (fun (acc : Int × Int) row =>
          let env := trapEnvAt18 zero18 first18 second18 epMass epVar row.1 row.2.1
          let wgt := ceilDiv (ch.multQ.num * env) (ch.multQ.den : Int)
          (acc.1 + wgt, acc.2 + mulHi18 wgt row.2.2)) (s0, 0)
      else if ch.zkMode == 1 then
        let s0 := mulHi18 zero18 ch.short0Mul18
        ch.wideRows.foldl (fun (acc : Int × Int) row =>
          let env := trapEnvAt18 zero18 first18 second18 epMass epVar row.1 row.2.1
          let wgt := ceilDiv (row.2.2.2.num * env) (row.2.2.2.den : Int)
          (acc.1 + wgt, acc.2 + mulHi18 wgt row.2.2.1)) (s0, 0)
      else
        let hs := ch.wideRows.map fun row =>
          trapEnvAt18 zero18 first18 second18 epMass epVar row.1 row.2.1
        if !checkCumAbelOk ch.wideRows hs then (-1, -1)
        else
          let nhs := match hs with | [] => [] | _ :: tl => tl ++ [(0 : Int)]
          ((hs.zip nhs).zip ch.wideRows).foldl (fun (acc : Int × Int) pair =>
            let lh := pair.1.1; let rh := pair.1.2
            let row := pair.2
            let dh := if bleInt rh lh then lh - rh else 0
            let wgt := ceilDiv (row.2.2.2.num * dh) (row.2.2.2.den : Int)
            (acc.1 + wgt, acc.2 + mulHi18 wgt row.2.2.1)) (0, 0)
    if bltInt sumPair.1 0 then false
    else
      let ts18 := ((ch.multQ.div ch.width).mul secondQ).to18Hi
      let endLo := ch.endQ.to18Lo
      let end2Lo := mulLo18 endLo endLo
      let logEnd := logRatHi18 ch.endQ (RatQ.ofNat 1)
      let shT := divHi18 ts18 endLo
      let lgT := mulHi18 ts18
        (divHi18 (logEnd + SW18) endLo + divHi18 ((RatQ.ofNat 1).add ch.halfW).to18Hi (2 * end2Lo))
      let A18 := sumPair.1 + shT
      let B0_18 := sumPair.2 + lgT
      let c18 := mulHi18 ch.gAlpha18 A18 + B0_18 + trivial18 + powers18 + bOmit18
      let s18 := A18 + omit18
      SwSci18.le18SciHi c18 e.1 && SwSci18.le18SciHi s18 e.2.1 && SwSci18.le18SciHi A18 e.2.2

def unpackBrIdxs (p0 : Nat) : List (Nat × Bool) :=
  let s0 := p0 % 4096; let p1 := p0 / 4096
  let sQ := p1 % 4096; let p2 := p1 / 4096
  let sH := p2 % 4096; let p3 := p2 / 4096
  let rD0 := p3 % 4096; let p4 := p3 / 4096
  let sD0 := p4 % 4096; let p5 := p4 / 4096
  let rDQ := p5 % 4096; let sDQ := p5 / 4096
  [(s0, false), (sQ, false), (sH, false), (rD0, true), (sD0, false), (rDQ, true), (sDQ, false)]

/-! ## 6. Certifiable `SwBin18` Mid-Range & Sharp Tail Range Checkers -/

def checkSwBinMidBox (stepInv j mantV em2u em2v omHi em2Hi em2Lo : Nat) (e10V : Int)
    (b : SwBin18) : Bool :=
  let k : Nat := j - 1
  let M18N : Nat := 1000000000000000000
  let cntErr20 : Nat :=
    ceilDivN (199 * em2v * (j * j * M20 + k * k * em2Hi)) (5000 * stepInv * stepInv * M20)
  let okCnt :=
    b.small.isEmpty && b.exactCount == 0 && bleInt 0 b.restCountSci.mant &&
    (let lhs : Nat := mantV * (omHi + cntErr20) * stepInv
     let rhsBase : Nat := b.restCountSci.mant.toNat * M20 * k
     if bleInt e10V b.restCountSci.exp10 then
       Nat.ble lhs (rhsBase * (10 ^ (b.restCountSci.exp10 - e10V).toNat))
     else
       Nat.ble (lhs * (10 ^ (e10V - b.restCountSci.exp10).toNat)) rhsBase)
  let aNum : Nat := (3 * k + 6 * stepInv) * M20 - (j + 6 * stepInv) * em2Lo
  let errPsi18 : Nat := ceilDivN (199 * em2u * aNum) (5000 * stepInv * M20 * 100)
  let em2uSq : Nat := em2u * em2u
  let errHiDisc18 : Nat := ceilDivN (8 * stepInv * em2uSq) (k * M20 * 100)
  let errHi18 : Nat := errPsi18 + errHiDisc18
  let k2 := k * k; let k3 := k2 * k; let k4 := k2 * k2
  let k5 := k4 * k; let k6 := k3 * k3; let k7 := k6 * k
  let mHi18 : Int :=
    (ceilDivN M18N k : Int) - (M18N / (2 * k2) : Int) + (ceilDivN M18N (3 * k3) : Int) -
    (M18N / (4 * k4) : Int) + (ceilDivN M18N (5 * k5) : Int) - (M18N / (6 * k6) : Int) +
    (ceilDivN M18N (7 * k7) : Int) + (errHi18 : Int)
  let okMass := bleInt 0 b.restMassHi28 && bleInt (mHi18 * SCALE) b.restMassHi28
  let errSLo18 : Nat := errHi18 + ceilDivN (3 * em2uSq) (M20 * 100)
  let okSLo := Nat.ble errSLo18 M18N && bltInt 0 b.survLo28 &&
    bleInt (b.survLo28 * (j : Int)) ((k : Int) * ((M18N - errSLo18 : Nat) : Int) * SCALE)
  let errNp18 : Nat :=
    ceilDivN (148 * em2u * (M20 - em2Lo)) (1000 * M20 * 100) +
      ceilDivN ((30 * stepInv + j) * em2uSq) (3 * stepInv * M20 * 100)
  let errLoDisc18 : Nat := ceilDivN (6 * stepInv * em2uSq) (k * M20 * 100)
  let errSHi18 : Nat := errPsi18 + errNp18 + errLoDisc18
  let x2Hi18 : Nat := ceilDivN (2 * errSHi18 * errSHi18) (3 * M18N)
  let facHi18 : Nat := M18N + errSHi18 + x2Hi18
  let okSHi := Nat.ble (3 * errSHi18) M18N && bleInt 0 b.survHi28 &&
    bleInt ((k : Int) * (facHi18 : Int) * SCALE) (b.survHi28 * (j : Int))
  okCnt && okMass && okSLo && okSHi

def checkSwBinMidStep (stepInv jStart eHi omHi em2Hi em2Lo : Nat) (tab : SwBinTab)
    (j mant : Nat) (e10 : Int) (em2u : Nat) : Option (Nat × Int × Nat) :=
  let ns := normSci20 (ceilDivN (mant * eHi) M20) e10
  let mantV := ns.1
  let e10V := ns.2
  let em2v := ceilDivN (em2u * em2Hi) M20
  if Nat.blt j jStart then some (mantV, e10V, em2v)
  else if checkSwBinMidBox stepInv j mantV em2u em2v omHi em2Hi em2Lo e10V (tab.get j) then
    some (mantV, e10V, em2v)
  else none

def checkSwBinMidChunk (stepInv jStart eHi omHi em2Hi em2Lo : Nat) (tab : SwBinTab)
    (fuel j mant : Nat) (e10 : Int) (em2u : Nat) : Option (Nat × Int × Nat) :=
  iterTailStep (checkSwBinMidStep stepInv jStart eHi omHi em2Hi em2Lo tab) fuel j mant e10 em2u

theorem checkSwBinMidChunk_add {stepInv jStart eHi omHi em2Hi em2Lo : Nat} {tab : SwBinTab}
    {a b j j' ab m0 m1 m2 u0 u1 u2 : Nat} {e0 e1 e2 : Int}
    (hj : j' = j + a) (hab : ab = a + b)
    (h1 : checkSwBinMidChunk stepInv jStart eHi omHi em2Hi em2Lo tab a j m0 e0 u0 = some (m1, e1, u1))
    (h2 : checkSwBinMidChunk stepInv jStart eHi omHi em2Hi em2Lo tab b j' m1 e1 u1 = some (m2, e2, u2)) :
    checkSwBinMidChunk stepInv jStart eHi omHi em2Hi em2Lo tab ab j m0 e0 u0 = some (m2, e2, u2) := by
  subst hj; subst hab
  exact iterTailStep_add _ a b j m0 m1 e0 e1 u0 u1 (m2, e2, u2) h1 h2

def checkSwBinTailBox (stepInv j mant qErr qNext omHi : Nat) (e10 : Int) (b : SwBin18) : Bool :=
  let k : Nat := j - 1
  let M18N : Nat := 1000000000000000000
  let okCnt :=
    b.small.isEmpty && b.exactCount == 0 && bleInt 0 b.restCountSci.mant &&
    (let lhs : Nat := mant * (omHi + qNext) * stepInv
     let rhsBase : Nat := b.restCountSci.mant.toNat * M20 * k
     if bleInt e10 b.restCountSci.exp10 then
       Nat.ble lhs (rhsBase * (10 ^ (b.restCountSci.exp10 - e10).toNat))
     else
       Nat.ble (lhs * (10 ^ (e10 - b.restCountSci.exp10).toNat)) rhsBase)
  let errHi18 : Nat := ceilDivN (25 * qErr * stepInv) (24 * k * 100) + 1
  let errLo18 : Nat := ceilDivN (15 * qErr * stepInv) (8 * k * 100) + 1
  let k2 := k * k; let k3 := k2 * k; let k4 := k2 * k2; let k5 := k4 * k
  let mHi18 : Int :=
    (ceilDivN M18N k : Int) - (M18N / (2 * k2) : Int) + (ceilDivN M18N (3 * k3) : Int) -
    (M18N / (4 * k4) : Int) + (ceilDivN M18N (5 * k5) : Int) + (errHi18 : Int)
  let okMass := bleInt 0 b.restMassHi28 && bleInt (mHi18 * SCALE) b.restMassHi28
  let okSLo := Nat.ble (errHi18 + 2) M18N && bltInt 0 b.survLo28 &&
    bleInt (b.survLo28 * (j : Int)) ((k : Int) * ((M18N - errHi18 - 2 : Nat) : Int) * SCALE)
  let okSHi := Nat.ble (3 * (errLo18 + 2)) M18N && bleInt 0 b.survHi28 &&
    bleInt ((k : Int) * ((M18N + errLo18 + 2 : Nat) : Int) * SCALE) (b.survHi28 * (j : Int))
  okCnt && okMass && okSLo && okSHi

def checkSwBinTailStep (stepInv jStart eHi omHi em4Hi : Nat) (tab : SwBinTab)
    (j mant : Nat) (e10 : Int) (qErr : Nat) : Option (Nat × Int × Nat) :=
  let ns := normSci20 (ceilDivN (mant * eHi) M20) e10
  let mantV := ns.1
  let e10V := ns.2
  let qV := ceilDivN (qErr * em4Hi) M20
  if Nat.blt j jStart then some (mantV, e10V, qV)
  else if checkSwBinTailBox stepInv j mantV qErr qV omHi e10V (tab.get j) then
    some (mantV, e10V, qV)
  else none

def checkSwBinTailChunk (stepInv jStart eHi omHi em4Hi : Nat) (tab : SwBinTab)
    (fuel j mant : Nat) (e10 : Int) (qErr : Nat) : Option (Nat × Int × Nat) :=
  iterTailStep (checkSwBinTailStep stepInv jStart eHi omHi em4Hi tab) fuel j mant e10 qErr

theorem checkSwBinTailChunk_add {stepInv jStart eHi omHi em4Hi : Nat} {tab : SwBinTab}
    {a b j j' ab m0 m1 m2 q0 q1 q2 : Nat} {e0 e1 e2 : Int}
    (hj : j' = j + a) (hab : ab = a + b)
    (h1 : checkSwBinTailChunk stepInv jStart eHi omHi em4Hi tab a j m0 e0 q0 = some (m1, e1, q1))
    (h2 : checkSwBinTailChunk stepInv jStart eHi omHi em4Hi tab b j' m1 e1 q1 = some (m2, e2, q2)) :
    checkSwBinTailChunk stepInv jStart eHi omHi em4Hi tab ab j m0 e0 q0 = some (m2, e2, q2) := by
  subst hj; subst hab
  exact iterTailStep_add _ a b j m0 m1 e0 e1 q0 q1 (m2, e2, q2) h1 h2


/-! ## 7. Prefix-Invariance Bridge for `runSwGapDp28` & Step Unfolding Lemmas -/

private theorem swAddGapBin28_fold_take (cost capSmall capBig : Nat)
    (hcost_pos : 0 < cost) (hcut : 3 * cost < capSmall) (hle : capSmall ≤ capBig)
    (st0 st1 : List Int) (hs0 : st0.length = capBig + 1) (hs1 : st1.length = capBig + 1) :
    ∀ (r : Nat) (cs : List Int) (c0 c1 : List Int),
      1 ≤ r → c0.length = capBig + 1 → c1.length = capBig + 1 →
      (cs.foldl (fun (acc : (List Int × List Int) × Nat) coeffHi =>
        let r' := acc.2
        if coeffHi == 0 then (acc.1, r' + 1)
        else
          let shift := r' * cost
          let k0 := swMinCap 0 r' cost
          let k1 := swMinCap 1 r' cost
          let addEnd := min (capBig + 1) ((r' + 2) * cost + 1)
          let old0 := if r' % 2 == 1 then st1 else st0
          let old1 := if r' % 2 == 1 then st0 else st1
          let p0 := if r' % 2 == 1 then (if r' == 1 then 0 else swMinCap 0 (r' - 1) cost, addEnd) else (capBig + 1, 0)
          let p1 := if r' % 2 == 0 then (swMinCap 1 (r' - 1) cost, addEnd) else (capBig + 1, 0)
          let n0 := swUpdGapRow28 coeffHi k0 shift p0.1 p0.2 acc.1.1 old0
          let n1 := swUpdGapRow28 coeffHi k1 shift p1.1 p1.2 acc.1.2 old1
          ((n0, n1), r' + 1)) ((c0, c1), r)).1.1.take (capSmall + 1) =
      ((cs.take (capSmall / cost + 1 - r)).foldl (fun (acc : (List Int × List Int) × Nat) coeffHi =>
        let r' := acc.2
        if coeffHi == 0 then (acc.1, r' + 1)
        else
          let shift := r' * cost
          let k0 := swMinCap 0 r' cost
          let k1 := swMinCap 1 r' cost
          let addEnd := min (capSmall + 1) ((r' + 2) * cost + 1)
          let old0 := if r' % 2 == 1 then st1.take (capSmall + 1) else st0.take (capSmall + 1)
          let old1 := if r' % 2 == 1 then st0.take (capSmall + 1) else st1.take (capSmall + 1)
          let p0 := if r' % 2 == 1 then (if r' == 1 then 0 else swMinCap 0 (r' - 1) cost, addEnd) else (capSmall + 1, 0)
          let p1 := if r' % 2 == 0 then (swMinCap 1 (r' - 1) cost, addEnd) else (capSmall + 1, 0)
          let n0 := swUpdGapRow28 coeffHi k0 shift p0.1 p0.2 acc.1.1 old0
          let n1 := swUpdGapRow28 coeffHi k1 shift p1.1 p1.2 acc.1.2 old1
          ((n0, n1), r' + 1)) ((c0.take (capSmall + 1), c1.take (capSmall + 1)), r)).1.1 ∧
      (cs.foldl (fun (acc : (List Int × List Int) × Nat) coeffHi =>
        let r' := acc.2
        if coeffHi == 0 then (acc.1, r' + 1)
        else
          let shift := r' * cost
          let k0 := swMinCap 0 r' cost
          let k1 := swMinCap 1 r' cost
          let addEnd := min (capBig + 1) ((r' + 2) * cost + 1)
          let old0 := if r' % 2 == 1 then st1 else st0
          let old1 := if r' % 2 == 1 then st0 else st1
          let p0 := if r' % 2 == 1 then (if r' == 1 then 0 else swMinCap 0 (r' - 1) cost, addEnd) else (capBig + 1, 0)
          let p1 := if r' % 2 == 0 then (swMinCap 1 (r' - 1) cost, addEnd) else (capBig + 1, 0)
          let n0 := swUpdGapRow28 coeffHi k0 shift p0.1 p0.2 acc.1.1 old0
          let n1 := swUpdGapRow28 coeffHi k1 shift p1.1 p1.2 acc.1.2 old1
          ((n0, n1), r' + 1)) ((c0, c1), r)).1.2.take (capSmall + 1) =
      ((cs.take (capSmall / cost + 1 - r)).foldl (fun (acc : (List Int × List Int) × Nat) coeffHi =>
        let r' := acc.2
        if coeffHi == 0 then (acc.1, r' + 1)
        else
          let shift := r' * cost
          let k0 := swMinCap 0 r' cost
          let k1 := swMinCap 1 r' cost
          let addEnd := min (capSmall + 1) ((r' + 2) * cost + 1)
          let old0 := if r' % 2 == 1 then st1.take (capSmall + 1) else st0.take (capSmall + 1)
          let old1 := if r' % 2 == 1 then st0.take (capSmall + 1) else st1.take (capSmall + 1)
          let p0 := if r' % 2 == 1 then (if r' == 1 then 0 else swMinCap 0 (r' - 1) cost, addEnd) else (capSmall + 1, 0)
          let p1 := if r' % 2 == 0 then (swMinCap 1 (r' - 1) cost, addEnd) else (capSmall + 1, 0)
          let n0 := swUpdGapRow28 coeffHi k0 shift p0.1 p0.2 acc.1.1 old0
          let n1 := swUpdGapRow28 coeffHi k1 shift p1.1 p1.2 acc.1.2 old1
          ((n0, n1), r' + 1)) ((c0.take (capSmall + 1), c1.take (capSmall + 1)), r)).1.2
  | r, [], c0, c1, _, _, _ => by simp
  | r, coeff :: rest, c0, c1, hr1, hc0, hc1 => by
    have hsh0 : r * cost ≤ swMinCap 0 r cost := by
      unfold swMinCap; simp only [beq_self_eq_true, ↓reduceIte]
      have : r ≤ 2 * ((r - 1) / 2) + 3 := by lia
      have := Nat.mul_le_mul_right cost this; lia
    have hsh1 : r * cost ≤ swMinCap 1 r cost := by
      unfold swMinCap
      by_cases h1 : r == 1
      · have hr : r = 1 := beq_iff_eq.mp h1; subst hr; simp
      · have h10 : ((1 : Nat) == 0) = false := by decide
        simp only [h1, h10, Bool.false_eq_true, ↓reduceIte]
        have : r ≤ 2 * ((r - 2) / 2) + 4 := by lia
        have := Nat.mul_le_mul_right cost this; lia
    by_cases hrem : r ≤ capSmall / cost
    · have hsub : capSmall / cost + 1 - r = (capSmall / cost + 1 - (r + 1)) + 1 := by lia
      rw [hsub, List.take_succ_cons, List.foldl_cons, List.foldl_cons]
      by_cases hcz : (coeff == 0) = true
      · simp only [hcz, ↓reduceIte]
        exact swAddGapBin28_fold_take cost capSmall capBig hcost_pos hcut hle st0 st1 hs0 hs1 (r + 1) rest c0 c1 (by lia) hc0 hc1
      · simp only [hcz, Bool.false_eq_true, ↓reduceIte]
        have hstop_eq : ∀ i, i < capSmall + 1 →
            (i < min (capBig + 1) ((r + 2) * cost + 1) ↔ i < min (capSmall + 1) ((r + 2) * cost + 1)) := by
          intro i hi; lia
        have ht0 :
            (swUpdGapRow28 coeff (swMinCap 0 r cost) (r * cost)
              (if r % 2 == 1 then (if r == 1 then 0 else swMinCap 0 (r - 1) cost) else capBig + 1)
              (if r % 2 == 1 then min (capBig + 1) ((r + 2) * cost + 1) else 0)
              c0 (if r % 2 == 1 then st1 else st0)).take (capSmall + 1) =
            swUpdGapRow28 coeff (swMinCap 0 r cost) (r * cost)
              (if r % 2 == 1 then (if r == 1 then 0 else swMinCap 0 (r - 1) cost) else capSmall + 1)
              (if r % 2 == 1 then min (capSmall + 1) ((r + 2) * cost + 1) else 0)
              (c0.take (capSmall + 1)) (if r % 2 == 1 then st1.take (capSmall + 1) else st0.take (capSmall + 1)) := by
          by_cases hpar : (r % 2 == 1) = true
          · simp only [hpar, ↓reduceIte]
            exact swUpdGapRow28_take hsh0 hstop_eq c0 st1
          · simp only [hpar, Bool.false_eq_true, ↓reduceIte]
            rw [swUpdGapRow28_take hsh0 (addStop₂ := 0) (fun _ _ => Iff.rfl)]
            -- Now both sides have `addStop = 0`, so `k < 0` is false regardless of `addFirst`!
            have hzero : ∀ (af₁ af₂ : Nat) (a b : List Int),
                swUpdGapRow28 coeff (swMinCap 0 r cost) (r * cost) af₁ 0 a b =
                swUpdGapRow28 coeff (swMinCap 0 r cost) (r * cost) af₂ 0 a b := by
              intro af₁ af₂ a b
              unfold swUpdGapRow28
              have hgo : ∀ (k : Nat) (cs os acc : List Int),
                  swUpdGapRow28.go coeff (swMinCap 0 r cost) (r * cost) af₁ 0 k cs os acc =
                  swUpdGapRow28.go coeff (swMinCap 0 r cost) (r * cost) af₂ 0 k cs os acc := by
                intro k cs; induction cs generalizing k with
                | nil => intro os acc; rfl
                | cons cv cs' ih =>
                  intro os acc; simp only [swUpdGapRow28.go, Nat.not_lt_zero, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                  exact ih (k + 1) _ _
              exact hgo 0 a b []
            exact hzero (capBig + 1) (capSmall + 1) _ _
        have ht1 :
            (swUpdGapRow28 coeff (swMinCap 1 r cost) (r * cost)
              (if r % 2 == 0 then swMinCap 1 (r - 1) cost else capBig + 1)
              (if r % 2 == 0 then min (capBig + 1) ((r + 2) * cost + 1) else 0)
              c1 (if r % 2 == 1 then st0 else st1)).take (capSmall + 1) =
            swUpdGapRow28 coeff (swMinCap 1 r cost) (r * cost)
              (if r % 2 == 0 then swMinCap 1 (r - 1) cost else capSmall + 1)
              (if r % 2 == 0 then min (capSmall + 1) ((r + 2) * cost + 1) else 0)
              (c1.take (capSmall + 1)) (if r % 2 == 1 then st0.take (capSmall + 1) else st1.take (capSmall + 1)) := by
          by_cases hpar : (r % 2 == 0) = true
          · have hodd : (r % 2 == 1) = false := by
              have hm : r % 2 = 0 := beq_iff_eq.mp hpar; simp [hm]
            simp only [hpar, hodd, Bool.false_eq_true, ↓reduceIte]
            exact swUpdGapRow28_take hsh1 hstop_eq c1 st1
          · have hodd : (r % 2 == 1) = true := by
              have hne : r % 2 ≠ 0 := fun h0 => hpar (beq_iff_eq.mpr h0)
              have hlt : r % 2 < 2 := Nat.mod_lt r (by decide)
              have : r % 2 = 1 := by lia
              exact beq_iff_eq.mpr this
            simp only [hpar, hodd, Bool.false_eq_true, ↓reduceIte]
            rw [swUpdGapRow28_take hsh1 (addStop₂ := 0) (fun _ _ => Iff.rfl)]
            have hzero : ∀ (af₁ af₂ : Nat) (a b : List Int),
                swUpdGapRow28 coeff (swMinCap 1 r cost) (r * cost) af₁ 0 a b =
                swUpdGapRow28 coeff (swMinCap 1 r cost) (r * cost) af₂ 0 a b := by
              intro af₁ af₂ a b
              unfold swUpdGapRow28
              have hgo : ∀ (k : Nat) (cs os acc : List Int),
                  swUpdGapRow28.go coeff (swMinCap 1 r cost) (r * cost) af₁ 0 k cs os acc =
                  swUpdGapRow28.go coeff (swMinCap 1 r cost) (r * cost) af₂ 0 k cs os acc := by
                intro k cs; induction cs generalizing k with
                | nil => intro os acc; rfl
                | cons cv cs' ih =>
                  intro os acc; simp only [swUpdGapRow28.go, Nat.not_lt_zero, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                  exact ih (k + 1) _ _
              exact hgo 0 a b []
            exact hzero (capBig + 1) (capSmall + 1) _ _
        have hih := swAddGapBin28_fold_take cost capSmall capBig hcost_pos hcut hle st0 st1 hs0 hs1 (r + 1) rest
          (swUpdGapRow28 coeff (swMinCap 0 r cost) (r * cost)
            (if r % 2 == 1 then (if r == 1 then 0 else swMinCap 0 (r - 1) cost) else capBig + 1)
            (if r % 2 == 1 then min (capBig + 1) ((r + 2) * cost + 1) else 0)
            c0 (if r % 2 == 1 then st1 else st0))
          (swUpdGapRow28 coeff (swMinCap 1 r cost) (r * cost)
            (if r % 2 == 0 then swMinCap 1 (r - 1) cost else capBig + 1)
            (if r % 2 == 0 then min (capBig + 1) ((r + 2) * cost + 1) else 0)
            c1 (if r % 2 == 1 then st0 else st1))
          (by lia) (by rw [swUpdGapRow28_length, hc0]) (by rw [swUpdGapRow28_length, hc1])
        rw [ht0, ht1] at hih
        simpa only [apply_ite Prod.fst, apply_ite Prod.snd] using hih
    · -- `r > capSmall / cost`: ALL thresholds `k0, k1, f0, f1` are `≥ capSmall + 1`!
      have hsub0 : capSmall / cost + 1 - r = 0 := by lia
      have hrc : capSmall < r * cost := by
        have hlt : capSmall / cost < r := by lia
        have hmul := Nat.mul_le_mul_right cost hlt
        have hdm := Nat.div_add_mod capSmall cost
        have hmod := Nat.mod_lt capSmall hcost_pos
        lia
      have hr4 : 4 ≤ r := by
        by_cases h4 : 4 ≤ r
        · exact h4
        · exfalso
          have : r ≤ 3 := by lia
          have : r * cost ≤ 3 * cost := Nat.mul_le_mul_right cost this
          lia
      have hk0_ge : capSmall + 1 ≤ swMinCap 0 r cost := by
        unfold swMinCap; simp only [beq_self_eq_true, ↓reduceIte]
        have : r ≤ 2 * ((r - 1) / 2) + 3 := by lia
        have := Nat.mul_le_mul_right cost this
        lia
      have hk1_ge : capSmall + 1 ≤ swMinCap 1 r cost := by
        unfold swMinCap
        have hr1ne : (r == 1) = false := by simp [show r ≠ 1 by lia]
        simp only [hr1ne, Bool.false_eq_true, ↓reduceIte]
        have : r ≤ 2 * ((r - 2) / 2) + 4 := by lia
        have := Nat.mul_le_mul_right cost this
        lia
      have hf0_ge : capSmall + 1 ≤ (if r % 2 == 1 then (if r == 1 then 0 else swMinCap 0 (r - 1) cost) else capBig + 1) := by
        by_cases hpar : (r % 2 == 1) = true
        · have hr1ne : (r == 1) = false := by simp [show r ≠ 1 by lia]
          simp only [hpar, hr1ne, Bool.false_eq_true, ↓reduceIte]
          unfold swMinCap; simp only [beq_self_eq_true, ↓reduceIte]
          have : r ≤ 2 * ((r - 1 - 1) / 2) + 3 := by lia
          have := Nat.mul_le_mul_right cost this
          lia
        · simp only [hpar, Bool.false_eq_true, ↓reduceIte]; lia
      have hf1_ge : capSmall + 1 ≤ (if r % 2 == 0 then swMinCap 1 (r - 1) cost else capBig + 1) := by
        by_cases hpar : (r % 2 == 0) = true
        · simp only [hpar, ↓reduceIte]
          unfold swMinCap
          have hr1ne : (r - 1 == 1) = false := by simp [show r - 1 ≠ 1 by lia]
          simp only [hr1ne, Bool.false_eq_true, ↓reduceIte]
          have : r ≤ 2 * ((r - 1 - 2) / 2) + 4 := by lia
          have := Nat.mul_le_mul_right cost this
          lia
        · simp only [hpar, Bool.false_eq_true, ↓reduceIte]; lia
      rw [hsub0, List.take_zero, List.foldl_nil, List.foldl_cons]
      by_cases hcz : (coeff == 0) = true
      · simp only [hcz, ↓reduceIte]
        have hih := swAddGapBin28_fold_take cost capSmall capBig hcost_pos hcut hle st0 st1 hs0 hs1 (r + 1) rest c0 c1 (by lia) hc0 hc1
        have hsub1 : capSmall / cost + 1 - (r + 1) = 0 := by lia
        rw [hsub1, List.take_zero, List.foldl_nil] at hih
        exact hih
      · simp only [hcz, Bool.false_eq_true, ↓reduceIte]
        have hn0 := swUpdGapRow28_take_noop (coeffHi := coeff) (addStop := if r % 2 == 1 then min (capBig + 1) ((r + 2) * cost + 1) else 0)
          hsh0 hk0_ge hf0_ge c0 (if r % 2 == 1 then st1 else st0)
        have hn1 := swUpdGapRow28_take_noop (coeffHi := coeff) (addStop := if r % 2 == 0 then min (capBig + 1) ((r + 2) * cost + 1) else 0)
          hsh1 hk1_ge hf1_ge c1 (if r % 2 == 1 then st0 else st1)
        have hih := swAddGapBin28_fold_take cost capSmall capBig hcost_pos hcut hle st0 st1 hs0 hs1 (r + 1) rest
          (swUpdGapRow28 coeff (swMinCap 0 r cost) (r * cost)
            (if r % 2 == 1 then (if r == 1 then 0 else swMinCap 0 (r - 1) cost) else capBig + 1)
            (if r % 2 == 1 then min (capBig + 1) ((r + 2) * cost + 1) else 0)
            c0 (if r % 2 == 1 then st1 else st0))
          (swUpdGapRow28 coeff (swMinCap 1 r cost) (r * cost)
            (if r % 2 == 0 then swMinCap 1 (r - 1) cost else capBig + 1)
            (if r % 2 == 0 then min (capBig + 1) ((r + 2) * cost + 1) else 0)
            c1 (if r % 2 == 1 then st0 else st1))
          (by lia) (by rw [swUpdGapRow28_length, hc0]) (by rw [swUpdGapRow28_length, hc1])
        have hsub1 : capSmall / cost + 1 - (r + 1) = 0 := by lia
        rw [hsub1, List.take_zero, List.foldl_nil, hn0, hn1] at hih
        simpa only [apply_ite Prod.fst, apply_ite Prod.snd] using hih

theorem checkSwBinMidStep_eq_some {stepInv jStart eHi omHi em2Hi em2Lo : Nat} {tab : SwBinTab}
    {j mant m' u' : Nat} {e10 e' : Int} {em2u : Nat}
    (h : checkSwBinMidStep stepInv jStart eHi omHi em2Hi em2Lo tab j mant e10 em2u = some (m', e', u')) :
    normSci20 (ceilDivN (mant * eHi) M20) e10 = (m', e') ∧
    u' = ceilDivN (em2u * em2Hi) M20 ∧
    (jStart ≤ j → checkSwBinMidBox stepInv j m' em2u u' omHi em2Hi em2Lo e' (tab.get j) = true) := by
  unfold checkSwBinMidStep at h
  dsimp only at h
  generalize hns : normSci20 (ceilDivN (mant * eHi) M20) e10 = ns at h ⊢
  generalize hu : ceilDivN (em2u * em2Hi) M20 = ev at h ⊢
  cases ns with
  | mk a b =>
    dsimp only at h
    split at h
    · rename_i hlt
      have hge : ¬ jStart ≤ j := by
        have : j < jStart := Nat.blt_eq.mp hlt; lia
      cases h
      exact ⟨rfl, rfl, fun hle => absurd hle hge⟩
    · split at h
      · rename_i _ hok
        cases h
        exact ⟨rfl, rfl, fun _ => hok⟩
      · cases h

theorem checkSwBinMidChunk_succ {stepInv jStart eHi omHi em2Hi em2Lo : Nat} {tab : SwBinTab}
    {fuel j mant mOut uOut : Nat} {e10 eOut : Int} {em2u : Nat}
    (h : checkSwBinMidChunk stepInv jStart eHi omHi em2Hi em2Lo tab (fuel + 1) j mant e10 em2u =
      some (mOut, eOut, uOut)) :
    ∃ m' e' u',
      checkSwBinMidStep stepInv jStart eHi omHi em2Hi em2Lo tab j mant e10 em2u = some (m', e', u') ∧
      checkSwBinMidChunk stepInv jStart eHi omHi em2Hi em2Lo tab fuel (j + 1) m' e' u' =
        some (mOut, eOut, uOut) := by
  unfold checkSwBinMidChunk at h ⊢
  unfold iterTailStep at h
  cases hs : checkSwBinMidStep stepInv jStart eHi omHi em2Hi em2Lo tab j mant e10 em2u with
  | none => rw [hs] at h; cases h
  | some v =>
    rw [hs] at h
    exact ⟨v.1, v.2.1, v.2.2, rfl, h⟩

theorem checkSwBinTailStep_eq_some {stepInv jStart eHi omHi em4Hi : Nat} {tab : SwBinTab}
    {j mant m' q' : Nat} {e10 e' : Int} {qErr : Nat}
    (h : checkSwBinTailStep stepInv jStart eHi omHi em4Hi tab j mant e10 qErr = some (m', e', q')) :
    normSci20 (ceilDivN (mant * eHi) M20) e10 = (m', e') ∧
    q' = ceilDivN (qErr * em4Hi) M20 ∧
    (jStart ≤ j → checkSwBinTailBox stepInv j m' qErr q' omHi e' (tab.get j) = true) := by
  unfold checkSwBinTailStep at h
  dsimp only at h
  generalize hns : normSci20 (ceilDivN (mant * eHi) M20) e10 = ns at h ⊢
  generalize hq : ceilDivN (qErr * em4Hi) M20 = qv at h ⊢
  cases ns with
  | mk a b =>
    dsimp only at h
    split at h
    · rename_i hlt
      have hge : ¬ jStart ≤ j := by
        have : j < jStart := Nat.blt_eq.mp hlt; lia
      cases h
      exact ⟨rfl, rfl, fun hle => absurd hle hge⟩
    · split at h
      · rename_i _ hok
        cases h
        exact ⟨rfl, rfl, fun _ => hok⟩
      · cases h

theorem checkSwBinTailChunk_succ {stepInv jStart eHi omHi em4Hi : Nat} {tab : SwBinTab}
    {fuel j mant mOut qOut : Nat} {e10 eOut : Int} {qErr : Nat}
    (h : checkSwBinTailChunk stepInv jStart eHi omHi em4Hi tab (fuel + 1) j mant e10 qErr =
      some (mOut, eOut, qOut)) :
    ∃ m' e' q',
      checkSwBinTailStep stepInv jStart eHi omHi em4Hi tab j mant e10 qErr = some (m', e', q') ∧
      checkSwBinTailChunk stepInv jStart eHi omHi em4Hi tab fuel (j + 1) m' e' q' =
        some (mOut, eOut, qOut) := by
  unfold checkSwBinTailChunk at h ⊢
  unfold iterTailStep at h
  cases hs : checkSwBinTailStep stepInv jStart eHi omHi em4Hi tab j mant e10 qErr with
  | none => rw [hs] at h; cases h
  | some v =>
    rw [hs] at h
    exact ⟨v.1, v.2.1, v.2.2, rfl, h⟩


/-! ## 8. Exact Prefix Invariance for `exactElemTail28`, `swBinElemCoeffs28`, `convolveElem28`, `runSwGapDp28` -/

private theorem exactElemTail28_step_length (p : Nat) (cs : List Int) :
    ((cs.zip ((0 : Int) :: cs.take (cs.length - 1))).map fun (c, prev) =>
      c + ceilDiv prev ((p - 1 : Nat) : Int)).length = cs.length := by
  cases cs with
  | nil => rfl
  | cons a tl =>
    simp [List.length_map, List.length_zip, List.length_take]

private theorem list_take_zip {α β : Type} :
    ∀ (m : Nat) (l₁ : List α) (l₂ : List β),
      (l₁.zip l₂).take m = (l₁.take m).zip (l₂.take m)
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | _ + 1, _ :: _, [] => rfl
  | m + 1, a :: l₁, b :: l₂ => by
    simp only [List.zip_cons_cons, List.take_succ_cons]
    exact congrArg ((a, b) :: ·) (list_take_zip m l₁ l₂)

private theorem exactElemTail28_step_take (p m : Nat) (cs : List Int) (hm : m ≤ cs.length) :
    (((cs.zip ((0 : Int) :: cs.take (cs.length - 1))).map fun (c, prev) =>
        c + ceilDiv prev ((p - 1 : Nat) : Int)).take m) =
      ((cs.take m).zip ((0 : Int) :: (cs.take m).take ((cs.take m).length - 1))).map fun (c, prev) =>
        c + ceilDiv prev ((p - 1 : Nat) : Int) := by
  cases m with
  | zero => simp
  | succ k =>
    rw [← List.map_take, list_take_zip]
    congr 1; congr 1
    simp only [List.take_succ_cons, List.length_take, Nat.min_eq_left hm, Nat.add_sub_cancel,
      List.take_take]
    congr 1
    rw [Nat.min_eq_left (by lia), Nat.min_eq_left (by lia)]

private theorem exactElemTail28_fold_take (m : Nat) :
    ∀ (ps : List Nat) (cs : List Int), m ≤ cs.length →
      (ps.foldl (fun coeffs p =>
        let prevs := (0 : Int) :: coeffs.take (coeffs.length - 1)
        (coeffs.zip prevs).map fun (c, prev) =>
          c + ceilDiv prev ((p - 1 : Nat) : Int)) cs).take m =
      ps.foldl (fun coeffs p =>
        let prevs := (0 : Int) :: coeffs.take (coeffs.length - 1)
        (coeffs.zip prevs).map fun (c, prev) =>
          c + ceilDiv prev ((p - 1 : Nat) : Int)) (cs.take m)
  | [], cs, _ => rfl
  | p :: ps', cs, hm => by
    simp only [List.foldl_cons]
    have hlen : ((cs.zip ((0 : Int) :: cs.take (cs.length - 1))).map fun (c, prev) =>
        c + ceilDiv prev ((p - 1 : Nat) : Int)).length = cs.length :=
      exactElemTail28_step_length p cs
    rw [exactElemTail28_fold_take m ps' _ (by rw [hlen]; exact hm)]
    rw [exactElemTail28_step_take p m cs hm]

theorem exactElemTail28_take (ps : List Nat) {r1 r2 : Nat} (hle : r1 ≤ r2) :
    (exactElemTail28 ps r2).take r1 = exactElemTail28 ps r1 := by
  unfold exactElemTail28
  by_cases h1 : r1 == 0
  · have hr1 : r1 = 0 := beq_iff_eq.mp h1; subst hr1; simp
  · by_cases hemp : ps.isEmpty = true
    · simp [hemp]
    · have hr2 : (r2 == 0) = false := by
        have : r1 ≠ 0 := fun h0 => h1 (beq_iff_eq.mpr h0)
        simp [show r2 ≠ 0 by lia]
      simp only [h1, hr2, hemp, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      have hdt : ∀ (l : List Int), (l.drop 1).take r1 = (l.take (r1 + 1)).drop 1 := by
        intro l; rw [List.drop_take, Nat.add_sub_cancel]
      rw [hdt]
      have hm : min r1 ps.length + 1 ≤ (SW28 :: List.replicate (min r2 ps.length) (0 : Int)).length := by
        simp; lia
      have hfold := exactElemTail28_fold_take (min r1 ps.length + 1) ps
        (SW28 :: List.replicate (min r2 ps.length) (0 : Int)) hm
      have hinit : (SW28 :: List.replicate (min r2 ps.length) (0 : Int)).take (min r1 ps.length + 1) =
          SW28 :: List.replicate (min r1 ps.length) (0 : Int) := by
        simp [List.take_succ_cons, List.take_replicate, Nat.min_eq_left (by lia : min r1 ps.length ≤ min r2 ps.length)]
      rw [hinit] at hfold
      have hlen_final :
          (ps.foldl (fun coeffs p =>
            let prevs := (0 : Int) :: coeffs.take (coeffs.length - 1)
            (coeffs.zip prevs).map fun (c, prev) =>
              c + ceilDiv prev ((p - 1 : Nat) : Int))
            (SW28 :: List.replicate (min r1 ps.length) (0 : Int))).length = min r1 ps.length + 1 := by
        have hfl : ∀ (l : List Nat) (cs : List Int),
            (l.foldl (fun coeffs p =>
              let prevs := (0 : Int) :: coeffs.take (coeffs.length - 1)
              (coeffs.zip prevs).map fun (c, prev) =>
                c + ceilDiv prev ((p - 1 : Nat) : Int)) cs).length = cs.length := by
          intro l; induction l with
          | nil => intro cs; rfl
          | cons q qs ih => intro cs; simp only [List.foldl_cons]; rw [ih, exactElemTail28_step_length]
        rw [hfl]; simp
      by_cases hmin : r1 ≤ ps.length
      · have hmeq : min r1 ps.length = r1 := Nat.min_eq_left hmin
        rw [hmeq] at hfold ⊢
        exact congrArg (List.drop 1) hfold
      · have hmeq : min r1 ps.length = ps.length := Nat.min_eq_right (by lia)
        have hmeq2 : min r2 ps.length = ps.length := Nat.min_eq_right (by lia)
        rw [hmeq] at hlen_final ⊢
        rw [hmeq2]
        rw [List.take_of_length_le (by rw [hlen_final]; lia)]

private theorem swBinElemCoeffs28_go_rev_acc (massHi28 : Int) :
    ∀ (f r : Nat) (topPrev : Int) (acc : List Int),
      swBinElemCoeffs28.go massHi28 f r topPrev acc =
        acc.reverse ++ swBinElemCoeffs28.go massHi28 f r topPrev []
  | 0, _, _, acc => by simp [swBinElemCoeffs28.go]
  | f + 1, r, topPrev, acc => by
    simp only [swBinElemCoeffs28.go]
    rw [swBinElemCoeffs28_go_rev_acc massHi28 f (r + 1) _ (_ :: acc),
        swBinElemCoeffs28_go_rev_acc massHi28 f (r + 1) _ [_]]
    simp [List.reverse_cons, List.append_assoc]

private theorem swBinElemCoeffs28_go_length (massHi28 : Int) :
    ∀ (f r : Nat) (topPrev : Int) (acc : List Int),
      (swBinElemCoeffs28.go massHi28 f r topPrev acc).length = acc.length + f
  | 0, _, _, acc => by simp [swBinElemCoeffs28.go]
  | f + 1, r, topPrev, acc => by
    simp only [swBinElemCoeffs28.go]
    rw [swBinElemCoeffs28_go_length massHi28 f (r + 1)]
    simp; lia

private theorem swBinElemCoeffs28_go_take (massHi28 : Int) :
    ∀ (r1 r2 r : Nat) (topPrev : Int), r1 ≤ r2 →
      (swBinElemCoeffs28.go massHi28 r2 r topPrev []).take r1 =
        swBinElemCoeffs28.go massHi28 r1 r topPrev []
  | 0, r2, r, topPrev, _ => by simp [swBinElemCoeffs28.go]
  | r1 + 1, 0, _, _, hle => by lia
  | r1 + 1, r2 + 1, r, topPrev, hle => by
    simp only [swBinElemCoeffs28.go]
    rw [swBinElemCoeffs28_go_rev_acc massHi28 r2 (r + 1) _ [_],
        swBinElemCoeffs28_go_rev_acc massHi28 r1 (r + 1) _ [_]]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
      List.take_succ_cons]
    congr 1
    exact swBinElemCoeffs28_go_take massHi28 r1 r2 (r + 1) _ (by lia)

theorem swBinElemCoeffs28_take (massHi28 : Int) {r1 r2 : Nat} (hle : r1 ≤ r2) :
    (swBinElemCoeffs28 massHi28 r2).take r1 = swBinElemCoeffs28 massHi28 r1 := by
  unfold swBinElemCoeffs28
  by_cases h1 : r1 == 0
  · have hr1 : r1 = 0 := beq_iff_eq.mp h1; subst hr1; simp
  · by_cases hm : bleInt massHi28 0 = true
    · simp [hm]
    · have hr2 : (r2 == 0) = false := by
        have : r1 ≠ 0 := fun h0 => h1 (beq_iff_eq.mpr h0)
        simp [show r2 ≠ 0 by lia]
      simp only [h1, hr2, hm, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      exact swBinElemCoeffs28_go_take massHi28 r1 r2 1 SW28 hle

theorem convolveElem28_take_exact (ps : List Nat) (massHi28 : Int) {r1 r2 : Nat} (hle : r1 ≤ r2) :
    (convolveElem28 (exactElemTail28 ps r2) (swBinElemCoeffs28 massHi28 r2) r2).take r1 =
      convolveElem28 (exactElemTail28 ps r1) (swBinElemCoeffs28 massHi28 r1) r1 := by
  by_cases hr1z : r1 = 0
  · subst hr1z; simp [convolveElem28]
  have hs_take := exactElemTail28_take ps hle
  have hr_take := swBinElemCoeffs28_take massHi28 hle
  have h1ne : (r1 == 0) = false := by simp [hr1z]
  have h2ne : (r2 == 0) = false := by simp [show r2 ≠ 0 by lia]
  have hlen_sw : ∀ r, (swBinElemCoeffs28 massHi28 r).length ≤ r := by
    intro r; unfold swBinElemCoeffs28
    split
    · simp
    · rw [swBinElemCoeffs28_go_length]; simp
  have hlen_ex : ∀ r, (exactElemTail28 ps r).length ≤ r := by
    intro r; unfold exactElemTail28
    split
    · simp
    · rw [List.length_drop]
      have hfl : ∀ (l : List Nat) (cs : List Int),
          (l.foldl (fun coeffs p =>
            let prevs := (0 : Int) :: coeffs.take (coeffs.length - 1)
            (coeffs.zip prevs).map fun (c, prev) =>
              c + ceilDiv prev ((p - 1 : Nat) : Int)) cs).length = cs.length := by
        intro l; induction l with
        | nil => intro cs; rfl
        | cons q qs ih => intro cs; simp only [List.foldl_cons]; rw [ih, exactElemTail28_step_length]
      rw [hfl]; simp; lia
  by_cases hps : ps.isEmpty = true
  · have hs1 : exactElemTail28 ps r1 = [] := by simp [exactElemTail28, hps]
    have hs2 : exactElemTail28 ps r2 = [] := by simp [exactElemTail28, hps]
    simp only [convolveElem28, h1ne, h2ne, hs1, hs2, List.isEmpty_nil, Bool.false_eq_true, ↓reduceIte,
      List.take_take, Nat.min_eq_left hle, hr_take]
    exact (List.take_of_length_le (hlen_sw r1)).symm
  · by_cases hm : bleInt massHi28 0 = true
    · have hr1e : swBinElemCoeffs28 massHi28 r1 = [] := by simp [swBinElemCoeffs28, hm]
      have hr2e : swBinElemCoeffs28 massHi28 r2 = [] := by simp [swBinElemCoeffs28, hm]
      have hsn1 : (exactElemTail28 ps r1).isEmpty = false := by
        have hlen : (exactElemTail28 ps r1).length = min r1 ps.length := by
          unfold exactElemTail28
          simp only [h1ne, hps, Bool.or_false, Bool.false_eq_true, ↓reduceIte, List.length_drop]
          have hfl : ∀ (l : List Nat) (cs : List Int),
              (l.foldl (fun coeffs p =>
                let prevs := (0 : Int) :: coeffs.take (coeffs.length - 1)
                (coeffs.zip prevs).map fun (c, prev) =>
                  c + ceilDiv prev ((p - 1 : Nat) : Int)) cs).length = cs.length := by
            intro l; induction l with
            | nil => intro cs; rfl
            | cons q qs ih => intro cs; simp only [List.foldl_cons]; rw [ih, exactElemTail28_step_length]
          rw [hfl]; simp
        have hpos : 0 < ps.length := by cases ps with | nil => simp at hps | cons _ _ => exact Nat.succ_pos _
        have hlen' : 0 < (exactElemTail28 ps r1).length := by rw [hlen]; lia
        cases h : exactElemTail28 ps r1 with
        | nil => rw [h] at hlen'; simp at hlen'
        | cons _ _ => rfl
      have hsn2 : (exactElemTail28 ps r2).isEmpty = false := by
        rw [← hs_take] at hsn1
        cases h : exactElemTail28 ps r2 with
        | nil => rw [h] at hsn1; simp at hsn1
        | cons _ _ => rfl
      simp only [convolveElem28, h1ne, h2ne, hr1e, hr2e, hsn1, hsn2, List.isEmpty_nil,
        Bool.false_eq_true, ↓reduceIte, List.take_take, Nat.min_eq_left hle, hs_take]
      exact (List.take_of_length_le (hlen_ex r1)).symm
    · -- Both `smallTail` and `restTail` are non-empty!
      have hplen : 0 < ps.length := by cases ps with | nil => simp at hps | cons _ _ => exact Nat.succ_pos _
      have hsLen : ∀ r, 0 < r → (exactElemTail28 ps r).length = min r ps.length := by
        intro r hr
        unfold exactElemTail28
        have hrne : (r == 0) = false := by simp [show r ≠ 0 by lia]
        simp only [hrne, hps, Bool.or_false, Bool.false_eq_true, ↓reduceIte, List.length_drop]
        have hfl : ∀ (l : List Nat) (cs : List Int),
            (l.foldl (fun coeffs p =>
              let prevs := (0 : Int) :: coeffs.take (coeffs.length - 1)
              (coeffs.zip prevs).map fun (c, prev) =>
                c + ceilDiv prev ((p - 1 : Nat) : Int)) cs).length = cs.length := by
          intro l; induction l with
          | nil => intro cs; rfl
          | cons q qs ih => intro cs; simp only [List.foldl_cons]; rw [ih, exactElemTail28_step_length]
        rw [hfl]; simp
      have hrLen : ∀ r, 0 < r → (swBinElemCoeffs28 massHi28 r).length = r := by
        intro r hr
        unfold swBinElemCoeffs28
        have hrne : (r == 0) = false := by simp [show r ≠ 0 by lia]
        simp only [hrne, hm, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
        rw [swBinElemCoeffs28_go_length]; simp
      have hsLen1 := hsLen r1 (by lia)
      have hsLen2 := hsLen r2 (by lia)
      have hrLen1 := hrLen r1 (by lia)
      have hrLen2 := hrLen r2 (by lia)
      have hsn1 : (exactElemTail28 ps r1).isEmpty = false := by
        cases h : exactElemTail28 ps r1 with
        | nil => rw [h] at hsLen1; simp at hsLen1; lia
        | cons _ _ => rfl
      have hsn2 : (exactElemTail28 ps r2).isEmpty = false := by
        cases h : exactElemTail28 ps r2 with
        | nil => rw [h] at hsLen2; simp at hsLen2; lia
        | cons _ _ => rfl
      have hrn1 : (swBinElemCoeffs28 massHi28 r1).isEmpty = false := by
        cases h : swBinElemCoeffs28 massHi28 r1 with
        | nil => rw [h] at hrLen1; simp at hrLen1; lia
        | cons _ _ => rfl
      have hrn2 : (swBinElemCoeffs28 massHi28 r2).isEmpty = false := by
        cases h : swBinElemCoeffs28 massHi28 r2 with
        | nil => rw [h] at hrLen2; simp at hrLen2; lia
        | cons _ _ => rfl
      unfold convolveElem28
      simp only [h1ne, h2ne, hsn1, hsn2, hrn1, hrn2, Bool.false_eq_true, ↓reduceIte]
      have hmax1 : min r1 ((exactElemTail28 ps r1).length + (swBinElemCoeffs28 massHi28 r1).length) = r1 := by
        rw [hsLen1, hrLen1]; lia
      have hmax2 : min r2 ((exactElemTail28 ps r2).length + (swBinElemCoeffs28 massHi28 r2).length) = r2 := by
        rw [hsLen2, hrLen2]; lia
      rw [hmax1, hmax2, ← List.map_take]
      have hrtake : (List.range r2).take r1 = List.range r1 := by
        apply List.ext_getElem
        · simp [Nat.min_eq_left hle]
        · intro i h1 h2; simp
      rw [hrtake]
      refine List.map_congr_left fun idx hidx => ?_
      have hidx_lt : idx < r1 := List.mem_range.mp hidx
      have hr_le : idx + 1 ≤ r1 := by lia
      have hlo1 : (if idx + 1 ≤ (swBinElemCoeffs28 massHi28 r1).length then 0 else idx + 1 - (swBinElemCoeffs28 massHi28 r1).length) = 0 := by
        rw [hrLen1]; simp [hr_le]
      have hlo2 : (if idx + 1 ≤ (swBinElemCoeffs28 massHi28 r2).length then 0 else idx + 1 - (swBinElemCoeffs28 massHi28 r2).length) = 0 := by
        rw [hrLen2]; simp [show idx + 1 ≤ r2 by lia]
      have hhi_eq : min (idx + 1) (exactElemTail28 ps r2).length = min (idx + 1) (exactElemTail28 ps r1).length := by
        rw [hsLen1, hsLen2]; lia
      simp only [hlo1, hlo2, hhi_eq]
      -- Now prove `sumLoop` agrees for all `k ≤ min (idx + 1) (exactElemTail28 ps r1).length`!
      let hi := min (idx + 1) (exactElemTail28 ps r1).length
      have hgetS : ∀ k, k ≤ hi →
          (SW28 :: exactElemTail28 ps r2).toArray.getD k 0 =
            (SW28 :: exactElemTail28 ps r1).toArray.getD k 0 := by
        intro k hk
        have hkr1 : k ≤ r1 := by lia
        cases k with
        | zero => simp [Array.getD]
        | succ k' =>
          have h1lt : k' < (exactElemTail28 ps r1).length := by lia
          have h2lt : k' < (exactElemTail28 ps r2).length := by rw [hsLen1] at h1lt; rw [hsLen2]; lia
          simp only [Array.getD, List.size_toArray, List.length_cons, Nat.add_lt_add_iff_right,
            h1lt, h2lt, ↓reduceDIte]
          have := congrArg (fun l => l[k']?) hs_take
          rw [List.getElem?_take_of_lt (by lia), List.getElem?_eq_getElem h2lt, List.getElem?_eq_getElem h1lt] at this
          exact Option.some.inj this
      have hgetR : ∀ k, k ≤ hi →
          (SW28 :: swBinElemCoeffs28 massHi28 r2).toArray.getD (idx + 1 - k) 0 =
            (SW28 :: swBinElemCoeffs28 massHi28 r1).toArray.getD (idx + 1 - k) 0 := by
        intro k hk
        have hdr1 : idx + 1 - k ≤ r1 := by lia
        cases hd : idx + 1 - k with
        | zero => simp [Array.getD]
        | succ d' =>
          have h1lt : d' < (swBinElemCoeffs28 massHi28 r1).length := by rw [hrLen1]; lia
          have h2lt : d' < (swBinElemCoeffs28 massHi28 r2).length := by rw [hrLen2]; lia
          simp only [Array.getD, List.size_toArray, List.length_cons, Nat.add_lt_add_iff_right,
            h1lt, h2lt, ↓reduceDIte]
          have := congrArg (fun l => l[d']?) hr_take
          rw [List.getElem?_take_of_lt (by lia), List.getElem?_eq_getElem h2lt, List.getElem?_eq_getElem h1lt] at this
          exact Option.some.inj this
      have hsum : ∀ (fuel k : Nat) (acc : Int),
          convolveElem28.sumLoop (SW28 :: exactElemTail28 ps r2).toArray (SW28 :: swBinElemCoeffs28 massHi28 r2).toArray
            (idx + 1) hi fuel k acc =
          convolveElem28.sumLoop (SW28 :: exactElemTail28 ps r1).toArray (SW28 :: swBinElemCoeffs28 massHi28 r1).toArray
            (idx + 1) hi fuel k acc := by
        intro fuel; induction fuel with
        | zero => intro _ _; rfl
        | succ f ih =>
          intro k acc
          simp only [convolveElem28.sumLoop]
          split
          · rfl
          · rename_i hle_k
            have hk : k ≤ hi := by lia
            rw [hgetS k hk, hgetR k hk]
            exact ih (k + 1) _
      exact hsum (hi + 1 - 0) 0 0

private theorem swAddGapBin28_take (cost capSmall capBig : Nat)
    (hcost_pos : 0 < cost) (hcut : 3 * cost < capSmall) (hle : capSmall ≤ capBig)
    (st0 st1 : List Int) (hs0 : st0.length = capBig + 1) (hs1 : st1.length = capBig + 1)
    (ps : List Nat) (massHi28 survLo28 : Int) :
    let resBig := swAddGapBin28 st0 st1 cost
      (convolveElem28 (exactElemTail28 ps (capBig / cost)) (swBinElemCoeffs28 massHi28 (capBig / cost)) (capBig / cost))
      survLo28
    let resSmall := swAddGapBin28 (st0.take (capSmall + 1)) (st1.take (capSmall + 1)) cost
      (convolveElem28 (exactElemTail28 ps (capSmall / cost)) (swBinElemCoeffs28 massHi28 (capSmall / cost)) (capSmall / cost))
      survLo28
    resBig.1.take (capSmall + 1) = resSmall.1 ∧ resBig.2.take (capSmall + 1) = resSmall.2 := by
  dsimp only
  unfold swAddGapBin28
  have hst0_take_len : (st0.take (capSmall + 1)).length = capSmall + 1 := by
    rw [List.length_take, hs0, Nat.min_eq_left (by lia)]
  rw [hs0, hst0_take_len]
  have hcost_ne : (cost == 0) = false := by simp [show cost ≠ 0 by lia]
  have hbig_ne : (capBig + 1 == 0) = false := by simp
  have hsm_ne : (capSmall + 1 == 0) = false := by simp
  simp only [hcost_ne, hbig_ne, hsm_ne, Bool.false_or]
  by_cases hsurv : bleInt survLo28 0 = true
  · simp [hsurv]
  · simp only [hsurv, Bool.false_eq_true, ↓reduceIte, ← List.map_take]
    have hrle : capSmall / cost ≤ capBig / cost := Nat.div_le_div_right hle
    have hconv := convolveElem28_take_exact ps massHi28 hrle
    have hfold := swAddGapBin28_fold_take cost capSmall capBig hcost_pos hcut hle st0 st1 hs0 hs1 1
      (convolveElem28 (exactElemTail28 ps (capBig / cost)) (swBinElemCoeffs28 massHi28 (capBig / cost)) (capBig / cost))
      st0 st1 (Nat.le_refl 1) hs0 hs1
    rw [Nat.add_sub_cancel, hconv] at hfold
    exact ⟨congrArg (List.map fun v => divHi28 v survLo28) hfold.1,
           congrArg (List.map fun v => divHi28 v survLo28) hfold.2⟩

private theorem runSwGapDp28_loop_lengths (binOf : Nat → SwBin18) (cap : Nat) :
    ∀ (f j : Nat) (st0 st1 : List Int),
      st0.length = cap + 1 → st1.length = cap + 1 →
      (runSwGapDp28.loop binOf cap f j st0 st1).1.length = cap + 1 ∧
      (runSwGapDp28.loop binOf cap f j st0 st1).2.length = cap + 1
  | 0, _, st0, st1, h0, h1 => ⟨h0, h1⟩
  | f + 1, j, st0, st1, h0, h1 => by
    simp only [runSwGapDp28.loop]
    split
    · exact runSwGapDp28_loop_lengths binOf cap f (j + 1) st0 st1 h0 h1
    · refine runSwGapDp28_loop_lengths binOf cap f (j + 1) _ _ ?_ ?_
      · unfold swAddGapBin28
        dsimp only
        split
        · exact h0
        · simp only [List.length_map]
          have hfl : ∀ (cs : List Int) (c0 c1 : List Int) (r : Nat),
              c0.length = cap + 1 → c1.length = cap + 1 →
              (cs.foldl (fun (acc : (List Int × List Int) × Nat) coeffHi =>
                let r' := acc.2
                if coeffHi == 0 then (acc.1, r' + 1)
                else
                  let shift := r' * j
                  let k0 := swMinCap 0 r' j
                  let k1 := swMinCap 1 r' j
                  let addEnd := min st0.length ((r' + 2) * j + 1)
                  let old0 := if r' % 2 == 1 then st1 else st0
                  let old1 := if r' % 2 == 1 then st0 else st1
                  let p0 := if r' % 2 == 1 then (if r' == 1 then 0 else swMinCap 0 (r' - 1) j, addEnd) else (st0.length, 0)
                  let p1 := if r' % 2 == 0 then (swMinCap 1 (r' - 1) j, addEnd) else (st0.length, 0)
                  let n0 := swUpdGapRow28 coeffHi k0 shift p0.1 p0.2 acc.1.1 old0
                  let n1 := swUpdGapRow28 coeffHi k1 shift p1.1 p1.2 acc.1.2 old1
                  ((n0, n1), r' + 1)) ((c0, c1), r)).1.1.length = cap + 1 := by
            intro cs; induction cs with
            | nil => intro c0 _ _ hc0 _; exact hc0
            | cons coeff rest ih =>
              intro c0 c1 r hc0 hc1
              simp only [List.foldl_cons]
              split
              · exact ih c0 c1 (r + 1) hc0 hc1
              · exact ih _ _ (r + 1) (by rw [swUpdGapRow28_length, hc0]) (by rw [swUpdGapRow28_length, hc1])
          exact hfl _ st0 st1 1 h0 h1
      · unfold swAddGapBin28
        dsimp only
        split
        · exact h1
        · simp only [List.length_map]
          have hfl : ∀ (cs : List Int) (c0 c1 : List Int) (r : Nat),
              c0.length = cap + 1 → c1.length = cap + 1 →
              (cs.foldl (fun (acc : (List Int × List Int) × Nat) coeffHi =>
                let r' := acc.2
                if coeffHi == 0 then (acc.1, r' + 1)
                else
                  let shift := r' * j
                  let k0 := swMinCap 0 r' j
                  let k1 := swMinCap 1 r' j
                  let addEnd := min st0.length ((r' + 2) * j + 1)
                  let old0 := if r' % 2 == 1 then st1 else st0
                  let old1 := if r' % 2 == 1 then st0 else st1
                  let p0 := if r' % 2 == 1 then (if r' == 1 then 0 else swMinCap 0 (r' - 1) j, addEnd) else (st0.length, 0)
                  let p1 := if r' % 2 == 0 then (swMinCap 1 (r' - 1) j, addEnd) else (st0.length, 0)
                  let n0 := swUpdGapRow28 coeffHi k0 shift p0.1 p0.2 acc.1.1 old0
                  let n1 := swUpdGapRow28 coeffHi k1 shift p1.1 p1.2 acc.1.2 old1
                  ((n0, n1), r' + 1)) ((c0, c1), r)).1.2.length = cap + 1 := by
            intro cs; induction cs with
            | nil => intro _ c1 _ _ hc1; exact hc1
            | cons coeff rest ih =>
              intro c0 c1 r hc0 hc1
              simp only [List.foldl_cons]
              split
              · exact ih c0 c1 (r + 1) hc0 hc1
              · exact ih _ _ (r + 1) (by rw [swUpdGapRow28_length, hc0]) (by rw [swUpdGapRow28_length, hc1])
          exact hfl _ st0 st1 1 h0 h1

theorem runSwGapDp28_loop_take (binOf : Nat → SwBin18) (capSmall capBig : Nat)
    (hle : capSmall ≤ capBig) :
    ∀ (f j : Nat) (st0 st1 : List Int),
      1 ≤ j → (f = 0 ∨ 3 * (j + f - 1) < capSmall) →
      st0.length = capBig + 1 → st1.length = capBig + 1 →
      (runSwGapDp28.loop binOf capBig f j st0 st1).1.take (capSmall + 1) =
        (runSwGapDp28.loop binOf capSmall f j (st0.take (capSmall + 1)) (st1.take (capSmall + 1))).1 ∧
      (runSwGapDp28.loop binOf capBig f j st0 st1).2.take (capSmall + 1) =
        (runSwGapDp28.loop binOf capSmall f j (st0.take (capSmall + 1)) (st1.take (capSmall + 1))).2
  | 0, _, _, _, _, _, _, _ => ⟨rfl, rfl⟩
  | f + 1, j, st0, st1, hj1, hcut, hs0, hs1 => by
    have hcut_j : 3 * j < capSmall := by
      rcases hcut with h0 | hlt
      · cases h0
      · lia
    have hcut_next : f = 0 ∨ 3 * (j + 1 + f - 1) < capSmall := by
      cases f with
      | zero => left; rfl
      | succ f' =>
        right
        rcases hcut with h0 | hlt
        · cases h0
        · have heq : j + 1 + (f' + 1) - 1 = j + (f' + 1 + 1) - 1 := by lia
          rw [heq]; exact hlt
    have hrbig_ne : (capBig / j == 0) = false := by
      have : 1 ≤ capBig / j := by
        have hlt : j ≤ capBig := by lia
        exact Nat.div_pos hlt (by lia)
      simp [show capBig / j ≠ 0 by lia]
    have hrsm_ne : (capSmall / j == 0) = false := by
      have : 1 ≤ capSmall / j := Nat.div_pos (by lia) (by lia)
      simp [show capSmall / j ≠ 0 by lia]
    simp only [runSwGapDp28.loop, hrbig_ne, hrsm_ne, Bool.false_or]
    by_cases hemp : ((binOf j).small.isEmpty && bleInt (binOf j).restMassHi28 0) = true
    · simp only [hemp, ↓reduceIte]
      exact runSwGapDp28_loop_take binOf capSmall capBig hle f (j + 1) st0 st1 (by lia) hcut_next hs0 hs1
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      have hst := swAddGapBin28_take j capSmall capBig (by lia) hcut_j hle st0 st1 hs0 hs1
        (binOf j).small (binOf j).restMassHi28 (binOf j).survLo28
      have hlen1 := (runSwGapDp28_loop_lengths binOf capBig 1 j st0 st1 hs0 hs1)
      -- Wait: compute length of swAddGapBin28 directly:
      have hadd_len :
          (swAddGapBin28 st0 st1 j
            (convolveElem28 (exactElemTail28 (binOf j).small (capBig / j))
              (swBinElemCoeffs28 (binOf j).restMassHi28 (capBig / j)) (capBig / j))
            (binOf j).survLo28).1.length = capBig + 1 ∧
          (swAddGapBin28 st0 st1 j
            (convolveElem28 (exactElemTail28 (binOf j).small (capBig / j))
              (swBinElemCoeffs28 (binOf j).restMassHi28 (capBig / j)) (capBig / j))
            (binOf j).survLo28).2.length = capBig + 1 := by
        simpa [runSwGapDp28.loop, hrbig_ne, hemp] using hlen1
      have hih := runSwGapDp28_loop_take binOf capSmall capBig hle f (j + 1)
        (swAddGapBin28 st0 st1 j
          (convolveElem28 (exactElemTail28 (binOf j).small (capBig / j))
            (swBinElemCoeffs28 (binOf j).restMassHi28 (capBig / j)) (capBig / j))
          (binOf j).survLo28).1
        (swAddGapBin28 st0 st1 j
          (convolveElem28 (exactElemTail28 (binOf j).small (capBig / j))
            (swBinElemCoeffs28 (binOf j).restMassHi28 (capBig / j)) (capBig / j))
          (binOf j).survLo28).2
        (by lia) hcut_next hadd_len.1 hadd_len.2
      rw [hst.1, hst.2] at hih
      exact hih

/-- **Single-Trajectory Gap DP Extraction (`runSwGapDp28_of_big`)**:
    Given the cached state `(st0, st1)` of `runSwGapDp28.loop binOf capBig cut 1`, extracts
    `runSwGapDp28 binOf cut capSmall = some (st0[capSmall]?)` for ANY `capSmall ≤ capBig`
    satisfying `cut = 0 ∨ 3 * cut < capSmall`! -/
theorem runSwGapDp28_of_big {binOf : Nat → SwBin18} {capSmall capBig cut : Nat}
    {stBig : List Int × List Int} {val : Int}
    (hle : capSmall ≤ capBig)
    (hcut : cut = 0 ∨ 3 * cut < capSmall)
    (hbig : runSwGapDp28.loop binOf capBig cut 1
      (List.replicate (capBig + 1) 0) (List.replicate (capBig + 1) 0) = stBig)
    (hget : stBig.1[capSmall]? = some val) :
    runSwGapDp28 binOf cut capSmall = some val := by
  unfold runSwGapDp28
  dsimp only
  have hcut' : cut = 0 ∨ 3 * (1 + cut - 1) < capSmall := by
    rcases hcut with rfl | hlt
    · left; rfl
    · right; lia
  have ht := (runSwGapDp28_loop_take binOf capSmall capBig hle cut 1
    (List.replicate (capBig + 1) 0) (List.replicate (capBig + 1) 0)
    (Nat.le_refl 1) hcut' (List.length_replicate) (List.length_replicate)).1
  have hrep : (List.replicate (capBig + 1) (0 : Int)).take (capSmall + 1) =
      List.replicate (capSmall + 1) (0 : Int) := by
    rw [List.take_replicate, Nat.min_eq_left (by lia)]
  rw [hbig, hrep] at ht
  rw [← ht, List.getElem?_take_of_lt (by lia), hget]

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
