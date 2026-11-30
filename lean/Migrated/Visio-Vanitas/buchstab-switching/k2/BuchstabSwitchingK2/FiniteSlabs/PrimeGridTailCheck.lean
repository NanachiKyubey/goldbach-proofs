import BuchstabSwitchingK2.FiniteSlabs.SharedDataExt

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Pure-Init Certified Pure-GRH Tail Verifier (`PrimeGridTailCheck.lean`)

Zero-Mathlib (`Init` + `SharedDataExt` only) computable tail checker and chunked `decide +kernel`
certificates for the pure-GRH tail bins (`u ≥ 110` for `sharedGrid1` / `sharedGridExt1`,
`u ≥ 118` for `sharedGrid2`). Splitting this pure-Init module out from `PrimeGridSharedValid.lean`
keeps peak RSS `< 1 GB` and compilation `< 3s`.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

def M20 : Nat := 100000000000000000000
def E1_HI : Nat := 271828182845904523560
def E2_HI : Nat := 164872127070012814692
def ONE_M_EM1_HI : Nat := 63212055882855767845
def ONE_M_EM2_HI : Nat := 39346934028736657644
def EM4_1_HI : Nat := 77880078307140486829
def EM4_2_HI : Nat := 88249690258459540289

def ceilDivN (n d : Nat) : Nat := (n + d - 1) / d

/-- Outward normalized base-10 upper step for `(e^{1/s})^j` at `M20 = 10^20` precision. -/
def normSci20 (mant : Nat) (e10 : Int) : Nat × Int :=
  if mant >= 10 * M20 then (ceilDivN mant 10, e10 + 1) else (mant, e10)

/-- Computable pure-integer verifier checking one `PrimeBinData` box at bin `j` (`u_lo ≥ 110`). -/
def checkGrhTailBox (stepInv j mant qErr omHi : Nat) (e10 : Int) (box : PrimeBinData) : Bool :=
  let bMant := box.countSci.mant
  let bE10 := box.countSci.exp10
  let okCnt :=
    if bleInt 0 bMant then
      let lhs : Nat := mant * (omHi + qErr) * stepInv
      let rhsBase : Nat := bMant.toNat * M20 * (j - 1)
      if bleInt e10 bE10 then
        Nat.ble lhs (rhsBase * (10 ^ (bE10 - e10).toNat))
      else
        Nat.ble (lhs * (10 ^ (e10 - bE10).toNat)) rhsBase
    else false
  let M18 : Nat := 1000000000000000000
  let k : Nat := j - 1
  let t1 := ceilDivN M18 k
  let t2 := M18 / (2 * k * k)
  let t3 := ceilDivN M18 (3 * k * k * k)
  let t4 := M18 / (4 * k * k * k * k)
  let t5 := ceilDivN M18 (5 * k * k * k * k * k)
  let mHi18 : Int := (t1 : Int) - (t2 : Int) + (t3 : Int) - (t4 : Int) + (t5 : Int) + 30000
  let okMass := bleInt (ceilDiv mHi18 100000000) box.massHi
  let okSq := bleInt 1 box.squareMassHi && bleInt box.massHi 10000000000
  let okS0 := bleInt 0 box.survivalLo
  let okSLo := bleInt (box.survivalLo * (j : Int) * 100000000000000)
    (((j - 1 : Nat) : Int) * 99999999999996 * SCALE)
  let okSHi := bleInt (((j - 1 : Nat) : Int) * 100000000000006 * SCALE)
    (box.survivalHi * (j : Int) * 100000000000000)
  okCnt && okMass && okSq && okS0 && okSLo && okSHi

/-- Single-bin step for `checkGrhTailChunk`. -/
def checkGrhTailStep (stepInv jStart eHi omHi em4Hi : Nat) (bins : BinTab)
    (j mant : Nat) (e10 : Int) (qErr : Nat) : Option (Nat × Int × Nat) :=
  let ns := normSci20 (ceilDivN (mant * eHi) M20) e10
  let qErr' := ceilDivN (qErr * em4Hi) M20
  let okThis :=
    if j < jStart then true
    else match bins.get j with
      | none => false
      | some box => checkGrhTailBox stepInv j ns.1 qErr' omHi ns.2 box
  if okThis then some (ns.1, ns.2, qErr') else none

/-- Generic state-passing iterator: keeps chunk concatenation completely opaque to `checkGrhTailBox`. -/
def iterTailStep (step : Nat → Nat → Int → Nat → Option (Nat × Int × Nat)) :
    Nat → Nat → Nat → Int → Nat → Option (Nat × Int × Nat)
  | 0, _, mant, e10, qErr => some (mant, e10, qErr)
  | fuel + 1, j, mant, e10, qErr =>
    match step j mant e10 qErr with
    | none => none
    | some (mant', e10', qErr') => iterTailStep step fuel (j + 1) mant' e10' qErr'

theorem iterTailStep_add (step : Nat → Nat → Int → Nat → Option (Nat × Int × Nat)) :
    ∀ (a b j mant m1 : Nat) (e10 e1 : Int) (qErr q1 : Nat) (res : Nat × Int × Nat),
      iterTailStep step a j mant e10 qErr = some (m1, e1, q1) →
      iterTailStep step b (j + a) m1 e1 q1 = some res →
      iterTailStep step (a + b) j mant e10 qErr = some res
  | 0, b, j, mant, m1, e10, e1, qErr, q1, res, h1, h2 => by
    cases h1
    rw [Nat.zero_add]
    rw [Nat.add_zero] at h2
    exact h2
  | a + 1, b, j, mant, m1, e10, e1, qErr, q1, res, h1, h2 => by
    rw [Nat.succ_add]
    dsimp only [iterTailStep] at h1 ⊢
    cases hs : step j mant e10 qErr with
    | none => rw [hs] at h1; cases h1
    | some st =>
      rw [hs] at h1
      cases st with
      | mk m' eq =>
        cases eq with
        | mk e' q' =>
          have hstep : j + 1 + a = j + (a + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 a]
          rw [← hstep] at h2
          exact iterTailStep_add step a b (j + 1) m' m1 e' e1 q' q1 res h1 h2

/-- Chunkable state-passing verifier stepping `fuel` bins from `j`, returning the ending
    `(mant, e10, qErr)` state iff every checked bin `j ≥ jStart` passes `checkGrhTailBox`. -/
def checkGrhTailChunk (stepInv jStart eHi omHi em4Hi : Nat) (bins : BinTab)
    (fuel j mant : Nat) (e10 : Int) (qErr : Nat) : Option (Nat × Int × Nat) :=
  iterTailStep (checkGrhTailStep stepInv jStart eHi omHi em4Hi bins) fuel j mant e10 qErr

theorem checkGrhTailChunk_add {stepInv jStart eHi omHi em4Hi : Nat} {bins : BinTab}
    {a b ab j j' mant m1 : Nat} {e10 e1 : Int} {qErr q1 : Nat} {res : Nat × Int × Nat}
    (hja : j + a = j') (hab : a + b = ab)
    (h1 : checkGrhTailChunk stepInv jStart eHi omHi em4Hi bins a j mant e10 qErr = some (m1, e1, q1))
    (h2 : checkGrhTailChunk stepInv jStart eHi omHi em4Hi bins b j' m1 e1 q1 = some res) :
    checkGrhTailChunk stepInv jStart eHi omHi em4Hi bins ab j mant e10 qErr = some res := by
  subst hja; subst hab
  exact iterTailStep_add _ a b j mant m1 e10 e1 qErr q1 res h1 h2

def checkGrhTailRange (stepInv jStart jEnd eHi omHi em4Hi : Nat) (bins : BinTab) : Bool :=
  (checkGrhTailChunk stepInv jStart eHi omHi em4Hi bins jEnd 1 M20 (-20)
    (24 * 10000000000000000000)).isSome

theorem checkGrhTailStep_eq_some {stepInv jStart eHi omHi em4Hi : Nat} {bins : BinTab}
    {j mant m' : Nat} {e10 e' : Int} {qErr q' : Nat}
    (hs : checkGrhTailStep stepInv jStart eHi omHi em4Hi bins j mant e10 qErr = some (m', e', q')) :
    normSci20 (ceilDivN (mant * eHi) M20) e10 = (m', e') ∧
    ceilDivN (qErr * em4Hi) M20 = q' ∧
    (jStart ≤ j → ∃ box, bins.get j = some box ∧ checkGrhTailBox stepInv j m' q' omHi e' box = true) := by
  have haux : ∀ (ns : Nat × Int) (qv : Nat) (ok : Bool),
      (if ok = true then some (ns.1, ns.2, qv) else none) = some (m', e', q') →
      ns = (m', e') ∧ qv = q' ∧ ok = true := by
    intro ⟨a, b⟩ qv ok h
    cases ok
    · cases h
    · cases h; exact ⟨rfl, rfl, rfl⟩
  have h1 := haux (normSci20 (ceilDivN (mant * eHi) M20) e10) (ceilDivN (qErr * em4Hi) M20)
    (if j < jStart then true else match bins.get j with
      | none => false
      | some box => checkGrhTailBox stepInv j (normSci20 (ceilDivN (mant * eHi) M20) e10).1
          (ceilDivN (qErr * em4Hi) M20) omHi (normSci20 (ceilDivN (mant * eHi) M20) e10).2 box)
    hs
  rcases h1 with ⟨hns, hq, hok⟩
  refine ⟨hns, hq, fun hge => ?_⟩
  rw [hns, hq] at hok
  have hnotlt : ¬ (j < jStart) := Nat.not_lt.mpr hge
  simp only [hnotlt, ↓reduceIte] at hok
  cases hget : bins.get j with
  | none => simp [hget] at hok
  | some box => rw [hget] at hok; exact ⟨box, rfl, hok⟩

theorem checkGrhTailChunk_succ {stepInv jStart eHi omHi em4Hi : Nat} {bins : BinTab}
    {fuel j mant : Nat} {e10 : Int} {qErr : Nat} {res : Nat × Int × Nat}
    (h : checkGrhTailChunk stepInv jStart eHi omHi em4Hi bins (fuel + 1) j mant e10 qErr = some res) :
    ∃ m' e' q',
      checkGrhTailStep stepInv jStart eHi omHi em4Hi bins j mant e10 qErr = some (m', e', q') ∧
      checkGrhTailChunk stepInv jStart eHi omHi em4Hi bins fuel (j + 1) m' e' q' = some res := by
  unfold checkGrhTailChunk at h ⊢
  dsimp only [iterTailStep] at h
  cases hstep : checkGrhTailStep stepInv jStart eHi omHi em4Hi bins j mant e10 qErr with
  | none => rw [hstep] at h; cases h
  | some st =>
    rw [hstep] at h
    cases st with
    | mk m' eq =>
      cases eq with
      | mk e' q' =>
        exact ⟨m', e', q', rfl, h⟩

-- Chunked 100-bin kernel verification (`set_option Elab.async false` -> `< 1 GB` RSS, `< 3s`!)

private theorem g1_c0 : checkGrhTailChunk 1 111 E1_HI ONE_M_EM1_HI EM4_1_HI SharedDataInternal.sharedGrid1.bins 110 1 M20 (-20) (24 * 10000000000000000000) = some (592097202766467035764, 27, 273598047) := by decide +kernel
private theorem g1_c1 : checkGrhTailChunk 1 111 E1_HI ONE_M_EM1_HI EM4_1_HI SharedDataInternal.sharedGrid1.bins 100 111 592097202766467035764 27 273598047 = some (159162664037792418928, 71, 4) := by decide +kernel
private theorem g1_c2 : checkGrhTailChunk 1 111 E1_HI ONE_M_EM1_HI EM4_1_HI SharedDataInternal.sharedGrid1.bins 93 211 159162664037792418928 71 4 = some (390146770821925694459, 111, 4) := by decide +kernel

theorem check_sharedGrid1_tail :
    checkGrhTailRange 1 111 303 E1_HI ONE_M_EM1_HI EM4_1_HI SharedDataInternal.sharedGrid1.bins = true := by
  unfold checkGrhTailRange
  have h1 := checkGrhTailChunk_add (j' := 111) (ab := 210) rfl rfl g1_c0 g1_c1
  have h2 := checkGrhTailChunk_add (j' := 211) (ab := 303) rfl rfl h1 g1_c2
  rw [h2]; rfl

private theorem g1e_c0 : checkGrhTailChunk 1 111 E1_HI ONE_M_EM1_HI EM4_1_HI sharedGridExt1.bins 110 1 M20 (-20) (24 * 10000000000000000000) = some (592097202766467035764, 27, 273598047) := by decide +kernel
private theorem g1e_c1 : checkGrhTailChunk 1 111 E1_HI ONE_M_EM1_HI EM4_1_HI sharedGridExt1.bins 100 111 592097202766467035764 27 273598047 = some (159162664037792418928, 71, 4) := by decide +kernel
private theorem g1e_c2 : checkGrhTailChunk 1 111 E1_HI ONE_M_EM1_HI EM4_1_HI sharedGridExt1.bins 100 211 159162664037792418928 71 4 = some (427847885537112369160, 114, 4) := by decide +kernel
private theorem g1e_c3 : checkGrhTailChunk 1 111 E1_HI ONE_M_EM1_HI EM4_1_HI sharedGridExt1.bins 100 311 427847885537112369160 114 4 = some (115010523520209958744, 158, 4) := by decide +kernel
private theorem g1e_c4 : checkGrhTailChunk 1 111 E1_HI ONE_M_EM1_HI EM4_1_HI sharedGridExt1.bins 100 411 115010523520209958744 158 4 = some (309161759763924217991, 201, 4) := by decide +kernel
private theorem g1e_c5 : checkGrhTailChunk 1 111 E1_HI ONE_M_EM1_HI EM4_1_HI sharedGridExt1.bins 100 511 309161759763924217991 201 4 = some (831063026015446682724, 244, 4) := by decide +kernel
private theorem g1e_c6 : checkGrhTailChunk 1 111 E1_HI ONE_M_EM1_HI EM4_1_HI sharedGridExt1.bins 100 611 831063026015446682724 244 4 = some (223399476616171117416, 288, 4) := by decide +kernel
private theorem g1e_c7 : checkGrhTailChunk 1 111 E1_HI ONE_M_EM1_HI EM4_1_HI sharedGridExt1.bins 100 711 223399476616171117416 288 4 = some (600523962564682495956, 331, 4) := by decide +kernel
private theorem g1e_c8 : checkGrhTailChunk 1 111 E1_HI ONE_M_EM1_HI EM4_1_HI sharedGridExt1.bins 100 811 600523962564682495956 331 4 = some (161427875784147424664, 375, 4) := by decide +kernel
private theorem g1e_c9 : checkGrhTailChunk 1 111 E1_HI ONE_M_EM1_HI EM4_1_HI sharedGridExt1.bins 100 911 161427875784147424664 375 4 = some (433937040062332524018, 418, 4) := by decide +kernel
private theorem g1e_c10 : checkGrhTailChunk 1 111 E1_HI ONE_M_EM1_HI EM4_1_HI sharedGridExt1.bins 100 1011 433937040062332524018 418 4 = some (116647359586051117754, 462, 4) := by decide +kernel
private theorem g1e_c11 : checkGrhTailChunk 1 111 E1_HI ONE_M_EM1_HI EM4_1_HI sharedGridExt1.bins 91 1111 116647359586051117754 462 4 = some (386965962161370711440, 501, 4) := by decide +kernel

theorem check_sharedGridExt1_tail :
    checkGrhTailRange 1 111 1201 E1_HI ONE_M_EM1_HI EM4_1_HI sharedGridExt1.bins = true := by
  unfold checkGrhTailRange
  have h1 := checkGrhTailChunk_add (j' := 111) (ab := 210) rfl rfl g1e_c0 g1e_c1
  have h2 := checkGrhTailChunk_add (j' := 211) (ab := 310) rfl rfl h1 g1e_c2
  have h3 := checkGrhTailChunk_add (j' := 311) (ab := 410) rfl rfl h2 g1e_c3
  have h4 := checkGrhTailChunk_add (j' := 411) (ab := 510) rfl rfl h3 g1e_c4
  have h5 := checkGrhTailChunk_add (j' := 511) (ab := 610) rfl rfl h4 g1e_c5
  have h6 := checkGrhTailChunk_add (j' := 611) (ab := 710) rfl rfl h5 g1e_c6
  have h7 := checkGrhTailChunk_add (j' := 711) (ab := 810) rfl rfl h6 g1e_c7
  have h8 := checkGrhTailChunk_add (j' := 811) (ab := 910) rfl rfl h7 g1e_c8
  have h9 := checkGrhTailChunk_add (j' := 911) (ab := 1010) rfl rfl h8 g1e_c9
  have h10 := checkGrhTailChunk_add (j' := 1011) (ab := 1110) rfl rfl h9 g1e_c10
  have h11 := checkGrhTailChunk_add (j' := 1111) (ab := 1201) rfl rfl h10 g1e_c11
  rw [h11]; rfl

private theorem g2_c0 : checkGrhTailChunk 2 237 E2_HI ONE_M_EM2_HI EM4_2_HI SharedDataInternal.sharedGrid2.bins 236 1 M20 (-20) (24 * 10000000000000000000) = some (176501688569176560214, 31, 37027474) := by decide +kernel
private theorem g2_c1 : checkGrhTailChunk 2 237 E2_HI ONE_M_EM2_HI EM4_2_HI SharedDataInternal.sharedGrid2.bins 100 237 176501688569176560214 31 37027474 = some (915109280529563407519, 52, 142) := by decide +kernel
private theorem g2_c2 : checkGrhTailChunk 2 237 E2_HI ONE_M_EM2_HI EM4_2_HI SharedDataInternal.sharedGrid2.bins 100 337 915109280529563407519 52 142 = some (474457214602296564813, 74, 8) := by decide +kernel
private theorem g2_c3 : checkGrhTailChunk 2 237 E2_HI ONE_M_EM2_HI EM4_2_HI SharedDataInternal.sharedGrid2.bins 100 437 474457214602296564813 74 8 = some (245992094362655009830, 96, 8) := by decide +kernel
private theorem g2_c4 : checkGrhTailChunk 2 237 E2_HI ONE_M_EM2_HI EM4_2_HI SharedDataInternal.sharedGrid2.bins 54 537 245992094362655009830 96 8 = some (130879661007602222129, 108, 8) := by decide +kernel

theorem check_sharedGrid2_tail :
    checkGrhTailRange 2 237 590 E2_HI ONE_M_EM2_HI EM4_2_HI SharedDataInternal.sharedGrid2.bins = true := by
  unfold checkGrhTailRange
  have h1 := checkGrhTailChunk_add (j' := 237) (ab := 336) rfl rfl g2_c0 g2_c1
  have h2 := checkGrhTailChunk_add (j' := 337) (ab := 436) rfl rfl h1 g2_c2
  have h3 := checkGrhTailChunk_add (j' := 437) (ab := 536) rfl rfl h2 g2_c3
  have h4 := checkGrhTailChunk_add (j' := 537) (ab := 590) rfl rfl h3 g2_c4
  rw [h4]; rfl

end BuchstabSwitchingK2.FiniteSlabs
