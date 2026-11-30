import BuchstabSwitchingK2.FiniteSlabs.PrimeGridTailCheck

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Pure-Init Certified Mid-Range Schoenfeld Verifier (`PrimeGridMidCheck.lean`)

Zero-Mathlib (`Init` + `PrimeGridTailCheck` only) computable mid-range checker and chunked
`decide +kernel` certificates verifying all 5 mid-range `u ∈ [19, 118)` bin ranges under
the Schoenfeld-scale `199 / 5000` (`0.0398`) `ψ(x)` envelope:

- `SharedDataInternal.sharedGrid8`: `j ∈ [153, 603]` (`451` bins, `u ∈ [19, 75.375]`)
- `SharedDataInternal.sharedGrid4`: `j ∈ [77, 458]` (`382` bins, `u ∈ [19, 114.5]`)
- `SharedDataInternal.sharedGrid2`: `j ∈ [39, 236]` (`198` bins, `u ∈ [19, 118]`)
- `SharedDataInternal.sharedGrid1`: `j ∈ [20, 110]` (`91` bins, `u ∈ [19, 110]`)
- `sharedGridExt1`: `j ∈ [20, 110]` (`91` bins, `u ∈ [19, 110]`)
-/

namespace BuchstabSwitchingK2.FiniteSlabs

def E4_HI : Nat := 128402541668774148413
def E8_HI : Nat := 113314845306682631685
def ONE_M_EM4_HI : Nat := 22119921692859513179
def ONE_M_EM8_HI : Nat := 11750309741540459716
def EM2_1_HI : Nat := 60653065971263342363
def EM2_1_LO : Nat := 60653065971263342354
def EM2_2_LO : Nat := 77880078307140486821
def EM2_4_LO : Nat := 88249690258459540284
def EM2_8_HI : Nat := 93941306281347578613
def EM2_8_LO : Nat := 93941306281347578611

/-- Computable pure-integer verifier checking one `PrimeBinData` box at bin `j`
    (`u_lo = (j - 1) / stepInv ≥ 19`) under `|ψ(x) - x| ≤ (199 / 5000) * √x * (log x)^2`. -/
def checkGrhMidBox (stepInv j mantV em2u em2v omHi em2Hi em2Lo : Nat) (e10V : Int)
    (box : PrimeBinData) : Bool :=
  let k : Nat := j - 1
  let bMant := box.countSci.mant
  let bE10 := box.countSci.exp10
  let cntErr20 : Nat :=
    ceilDivN (199 * em2v * (j * j * M20 + k * k * em2Hi)) (5000 * stepInv * stepInv * M20)
  let okCnt :=
    if bleInt 0 bMant then
      let lhs : Nat := mantV * (omHi + cntErr20) * stepInv
      let rhsBase : Nat := bMant.toNat * M20 * k
      if bleInt e10V bE10 then
        Nat.ble lhs (rhsBase * (10 ^ (bE10 - e10V).toNat))
      else
        Nat.ble (lhs * (10 ^ (e10V - bE10).toNat)) rhsBase
    else false
  let M18 : Nat := 1000000000000000000
  let aNum : Nat := (3 * k + 6 * stepInv) * M20 - (j + 6 * stepInv) * em2Lo
  let errPsi18 : Nat := ceilDivN (199 * em2u * aNum) (5000 * stepInv * M20 * 100)
  let em2uSq : Nat := em2u * em2u
  let errHiDisc18 : Nat := ceilDivN (8 * stepInv * em2uSq) (k * M20 * 100)
  let errHi18 : Nat := errPsi18 + errHiDisc18
  let k2 : Nat := k * k
  let k3 : Nat := k2 * k
  let k4 : Nat := k2 * k2
  let k5 : Nat := k4 * k
  let k6 : Nat := k3 * k3
  let k7 : Nat := k6 * k
  let t1 := ceilDivN M18 k
  let t2 := M18 / (2 * k2)
  let t3 := ceilDivN M18 (3 * k3)
  let t4 := M18 / (4 * k4)
  let t5 := ceilDivN M18 (5 * k5)
  let t6 := M18 / (6 * k6)
  let t7 := ceilDivN M18 (7 * k7)
  let mHi18 : Int :=
    (t1 : Int) - (t2 : Int) + (t3 : Int) - (t4 : Int) + (t5 : Int) - (t6 : Int) + (t7 : Int) +
      (errHi18 : Int)
  let okMass := bleInt (ceilDiv mHi18 100000000) box.massHi
  let okSq := bleInt 0 box.massHi &&
    bleInt (box.massHi * (em2uSq : Int)) (box.squareMassHi * ((M20 * M20 : Nat) : Int))
  let okS0 := bleInt 0 box.survivalLo
  let errSLo18 : Nat := errHi18 + ceilDivN (3 * em2uSq) (M20 * 100)
  let okSLo := Nat.ble errSLo18 M18 &&
    bleInt (box.survivalLo * (j : Int) * (M18 : Int))
      ((k : Int) * ((M18 - errSLo18 : Nat) : Int) * SCALE)
  let errNp18 : Nat :=
    ceilDivN (148 * em2u * (M20 - em2Lo)) (1000 * M20 * 100) +
      ceilDivN ((30 * stepInv + j) * em2uSq) (3 * stepInv * M20 * 100)
  let errLoDisc18 : Nat := ceilDivN (6 * stepInv * em2uSq) (k * M20 * 100)
  let errSHi18 : Nat := errPsi18 + errNp18 + errLoDisc18
  let x2Hi18 : Nat := ceilDivN (2 * errSHi18 * errSHi18) (3 * M18)
  let facHi18 : Nat := M18 + errSHi18 + x2Hi18
  let okSHi := Nat.ble (3 * errSHi18) M18 &&
    bleInt ((k : Int) * (facHi18 : Int) * SCALE) (box.survivalHi * (j : Int) * (M18 : Int))
  okCnt && okMass && okSq && okS0 && okSLo && okSHi

/-- Single-bin step for `checkGrhMidChunk`. -/
def checkGrhMidStep (stepInv jStart eHi omHi em2Hi em2Lo : Nat) (bins : BinTab)
    (j mant : Nat) (e10 : Int) (em2u : Nat) : Option (Nat × Int × Nat) :=
  let ns := normSci20 (ceilDivN (mant * eHi) M20) e10
  let em2v := ceilDivN (em2u * em2Hi) M20
  let okThis :=
    if j < jStart then true
    else match bins.get j with
      | none => false
      | some box => checkGrhMidBox stepInv j ns.1 em2u em2v omHi em2Hi em2Lo ns.2 box
  if okThis then some (ns.1, ns.2, em2v) else none

/-- Chunkable state-passing verifier stepping `fuel` bins from `j`, returning the ending
    `(mant, e10, em2)` state iff every checked bin `j ≥ jStart` passes `checkGrhMidBox`. -/
def checkGrhMidChunk (stepInv jStart eHi omHi em2Hi em2Lo : Nat) (bins : BinTab)
    (fuel j mant : Nat) (e10 : Int) (em2u : Nat) : Option (Nat × Int × Nat) :=
  iterTailStep (checkGrhMidStep stepInv jStart eHi omHi em2Hi em2Lo bins) fuel j mant e10 em2u

theorem checkGrhMidChunk_add {stepInv jStart eHi omHi em2Hi em2Lo : Nat} {bins : BinTab}
    {a b ab j j' mant m1 : Nat} {e10 e1 : Int} {em2u em2_1 : Nat} {res : Nat × Int × Nat}
    (hja : j + a = j') (hab : a + b = ab)
    (h1 : checkGrhMidChunk stepInv jStart eHi omHi em2Hi em2Lo bins a j mant e10 em2u =
      some (m1, e1, em2_1))
    (h2 : checkGrhMidChunk stepInv jStart eHi omHi em2Hi em2Lo bins b j' m1 e1 em2_1 = some res) :
    checkGrhMidChunk stepInv jStart eHi omHi em2Hi em2Lo bins ab j mant e10 em2u = some res := by
  subst hja; subst hab
  exact iterTailStep_add _ a b j mant m1 e10 e1 em2u em2_1 res h1 h2

def checkGrhMidRange (stepInv jStart jEnd eHi omHi em2Hi em2Lo : Nat) (bins : BinTab) : Bool :=
  (checkGrhMidChunk stepInv jStart eHi omHi em2Hi em2Lo bins jEnd 1 M20 (-20) M20).isSome

theorem checkGrhMidStep_eq_some {stepInv jStart eHi omHi em2Hi em2Lo : Nat} {bins : BinTab}
    {j mant m' : Nat} {e10 e' : Int} {em2u em2v : Nat}
    (hs : checkGrhMidStep stepInv jStart eHi omHi em2Hi em2Lo bins j mant e10 em2u =
      some (m', e', em2v)) :
    normSci20 (ceilDivN (mant * eHi) M20) e10 = (m', e') ∧
    ceilDivN (em2u * em2Hi) M20 = em2v ∧
    (jStart ≤ j → ∃ box, bins.get j = some box ∧
      checkGrhMidBox stepInv j m' em2u em2v omHi em2Hi em2Lo e' box = true) := by
  have haux : ∀ (ns : Nat × Int) (qv : Nat) (ok : Bool),
      (if ok = true then some (ns.1, ns.2, qv) else none) = some (m', e', em2v) →
      ns = (m', e') ∧ qv = em2v ∧ ok = true := by
    intro ⟨a, b⟩ qv ok h
    cases ok
    · cases h
    · cases h; exact ⟨rfl, rfl, rfl⟩
  have h1 := haux (normSci20 (ceilDivN (mant * eHi) M20) e10) (ceilDivN (em2u * em2Hi) M20)
    (if j < jStart then true else match bins.get j with
      | none => false
      | some box => checkGrhMidBox stepInv j (normSci20 (ceilDivN (mant * eHi) M20) e10).1
          em2u (ceilDivN (em2u * em2Hi) M20) omHi em2Hi em2Lo
          (normSci20 (ceilDivN (mant * eHi) M20) e10).2 box)
    hs
  rcases h1 with ⟨hns, hq, hok⟩
  refine ⟨hns, hq, fun hge => ?_⟩
  rw [hns, hq] at hok
  have hnotlt : ¬ (j < jStart) := Nat.not_lt.mpr hge
  simp only [hnotlt, ↓reduceIte] at hok
  cases hget : bins.get j with
  | none => simp [hget] at hok
  | some box => rw [hget] at hok; exact ⟨box, rfl, hok⟩

theorem checkGrhMidChunk_succ {stepInv jStart eHi omHi em2Hi em2Lo : Nat} {bins : BinTab}
    {fuel j mant : Nat} {e10 : Int} {em2u : Nat} {res : Nat × Int × Nat}
    (h : checkGrhMidChunk stepInv jStart eHi omHi em2Hi em2Lo bins (fuel + 1) j mant e10 em2u =
      some res) :
    ∃ m' e' em2v,
      checkGrhMidStep stepInv jStart eHi omHi em2Hi em2Lo bins j mant e10 em2u =
        some (m', e', em2v) ∧
      checkGrhMidChunk stepInv jStart eHi omHi em2Hi em2Lo bins fuel (j + 1) m' e' em2v =
        some res := by
  unfold checkGrhMidChunk at h ⊢
  dsimp only [iterTailStep] at h
  cases hstep : checkGrhMidStep stepInv jStart eHi omHi em2Hi em2Lo bins j mant e10 em2u with
  | none => rw [hstep] at h; cases h
  | some st =>
    rw [hstep] at h
    cases st with
    | mk m' eq =>
      cases eq with
      | mk e' em2v =>
        exact ⟨m', e', em2v, rfl, h⟩

-- Chunked 50-bin pure-kernel verification (`set_option Elab.async false` -> `< 1 GB` RSS, `< 5s`)

-- 1. `sharedGrid8`: `j ∈ [153, 603]` (`451` bins, `u ∈ [19, 75.375]`)
private theorem mid_g8_c0 : checkGrhMidChunk 8 153 E8_HI ONE_M_EM8_HI EM2_8_HI EM2_8_LO SharedDataInternal.sharedGrid8.bins 152 1 M20 (-20) M20 = some (178482300963187261396, (-12), 7485182988770068) := by decide +kernel
private theorem mid_g8_c1 : checkGrhMidChunk 8 153 E8_HI ONE_M_EM8_HI EM2_8_HI EM2_8_LO SharedDataInternal.sharedGrid8.bins 50 153 178482300963187261396 (-12) 7485182988770068 = some (924561208752457760324, (-10), 328875988136657) := by decide +kernel
private theorem mid_g8_c2 : checkGrhMidChunk 8 153 E8_HI ONE_M_EM8_HI EM2_8_HI EM2_8_LO SharedDataInternal.sharedGrid8.bins 50 203 924561208752457760324 (-10) 328875988136657 = some (478934563324637273215, (-7), 14449802461100) := by decide +kernel
private theorem mid_g8_c3 : checkGrhMidChunk 8 153 E8_HI ONE_M_EM8_HI EM2_8_HI EM2_8_LO SharedDataInternal.sharedGrid8.bins 50 253 478934563324637273215 (-7) 14449802461100 = some (248094245979094279272, (-4), 634880011614) := by decide +kernel
private theorem mid_g8_c4 : checkGrhMidChunk 8 153 E8_HI ONE_M_EM8_HI EM2_8_HI EM2_8_LO SharedDataInternal.sharedGrid8.bins 50 303 248094245979094279272 (-4) 634880011614 = some (128516001143593083681, (-1), 27894680938) := by decide +kernel
private theorem mid_g8_c5 : checkGrhMidChunk 8 153 E8_HI ONE_M_EM8_HI EM2_8_HI EM2_8_LO SharedDataInternal.sharedGrid8.bins 50 353 128516001143593083681 (-1) 27894680938 = some (665729367674725274220, 1, 1225606752) := by decide +kernel
private theorem mid_g8_c6 : checkGrhMidChunk 8 153 E8_HI ONE_M_EM8_HI EM2_8_HI EM2_8_LO SharedDataInternal.sharedGrid8.bins 50 403 665729367674725274220 1 1225606752 = some (344856350213853667396, 4, 53849411) := by decide +kernel
private theorem mid_g8_c7 : checkGrhMidChunk 8 153 E8_HI ONE_M_EM8_HI EM2_8_HI EM2_8_LO SharedDataInternal.sharedGrid8.bins 50 453 344856350213853667396 4 53849411 = some (178640012079093334113, 7, 2365986) := by decide +kernel
private theorem mid_g8_c8 : checkGrhMidChunk 8 153 E8_HI ONE_M_EM8_HI EM2_8_HI EM2_8_LO SharedDataInternal.sharedGrid8.bins 50 503 178640012079093334113 7 2365986 = some (925378172558778770433, 9, 103962) := by decide +kernel
private theorem mid_g8_c9 : checkGrhMidChunk 8 153 E8_HI ONE_M_EM8_HI EM2_8_HI EM2_8_LO SharedDataInternal.sharedGrid8.bins 50 553 925378172558778770433 9 103962 = some (479357761053601419963, 12, 4575) := by decide +kernel
private theorem mid_g8_c10 : checkGrhMidChunk 8 153 E8_HI ONE_M_EM8_HI EM2_8_HI EM2_8_LO SharedDataInternal.sharedGrid8.bins 1 603 479357761053601419963 12 4575 = some (543183505403465812735, 12, 4298) := by decide +kernel

theorem check_sharedGrid8_mid :
    checkGrhMidRange 8 153 603 E8_HI ONE_M_EM8_HI EM2_8_HI EM2_8_LO
      SharedDataInternal.sharedGrid8.bins = true := by
  unfold checkGrhMidRange
  have h1 := checkGrhMidChunk_add (j' := 153) (ab := 202) rfl rfl mid_g8_c0 mid_g8_c1
  have h2 := checkGrhMidChunk_add (j' := 203) (ab := 252) rfl rfl h1 mid_g8_c2
  have h3 := checkGrhMidChunk_add (j' := 253) (ab := 302) rfl rfl h2 mid_g8_c3
  have h4 := checkGrhMidChunk_add (j' := 303) (ab := 352) rfl rfl h3 mid_g8_c4
  have h5 := checkGrhMidChunk_add (j' := 353) (ab := 402) rfl rfl h4 mid_g8_c5
  have h6 := checkGrhMidChunk_add (j' := 403) (ab := 452) rfl rfl h5 mid_g8_c6
  have h7 := checkGrhMidChunk_add (j' := 453) (ab := 502) rfl rfl h6 mid_g8_c7
  have h8 := checkGrhMidChunk_add (j' := 503) (ab := 552) rfl rfl h7 mid_g8_c8
  have h9 := checkGrhMidChunk_add (j' := 553) (ab := 602) rfl rfl h8 mid_g8_c9
  have h10 := checkGrhMidChunk_add (j' := 603) (ab := 603) rfl rfl h9 mid_g8_c10
  rw [h10]; rfl

-- 2. `sharedGrid4`: `j ∈ [77, 458]` (`382` bins, `u ∈ [19, 114.5]`)
private theorem mid_g4_c0 : checkGrhMidChunk 4 77 E4_HI ONE_M_EM4_HI EM4_2_HI EM2_4_LO SharedDataInternal.sharedGrid4.bins 76 1 M20 (-20) M20 = some (178482300963187261471, (-12), 7485182988770065) := by decide +kernel
private theorem mid_g4_c1 : checkGrhMidChunk 4 77 E4_HI ONE_M_EM4_HI EM4_2_HI EM2_4_LO SharedDataInternal.sharedGrid4.bins 50 77 178482300963187261471 (-12) 7485182988770065 = some (478934563324637273542, (-7), 14449802461096) := by decide +kernel
private theorem mid_g4_c2 : checkGrhMidChunk 4 77 E4_HI ONE_M_EM4_HI EM4_2_HI EM2_4_LO SharedDataInternal.sharedGrid4.bins 50 127 478934563324637273542 (-7) 14449802461096 = some (128516001143593083801, (-1), 27894680933) := by decide +kernel
private theorem mid_g4_c3 : checkGrhMidChunk 4 77 E4_HI ONE_M_EM4_HI EM4_2_HI EM2_4_LO SharedDataInternal.sharedGrid4.bins 50 177 128516001143593083801 (-1) 27894680933 = some (344856350213853667803, 4, 53849407) := by decide +kernel
private theorem mid_g4_c4 : checkGrhMidChunk 4 77 E4_HI ONE_M_EM4_HI EM4_2_HI EM2_4_LO SharedDataInternal.sharedGrid4.bins 50 227 344856350213853667803 4 53849407 = some (925378172558778771779, 9, 103958) := by decide +kernel
private theorem mid_g4_c5 : checkGrhMidChunk 4 77 E4_HI ONE_M_EM4_HI EM4_2_HI EM2_4_LO SharedDataInternal.sharedGrid4.bins 50 277 925378172558778771779 9 103958 = some (248313467830068224779, 15, 205) := by decide +kernel
private theorem mid_g4_c6 : checkGrhMidChunk 4 77 E4_HI ONE_M_EM4_HI EM4_2_HI EM2_4_LO SharedDataInternal.sharedGrid4.bins 50 327 248313467830068224779 15 205 = some (666317621641089594956, 20, 8) := by decide +kernel
private theorem mid_g4_c7 : checkGrhMidChunk 4 77 E4_HI ONE_M_EM4_HI EM4_2_HI EM2_4_LO SharedDataInternal.sharedGrid4.bins 50 377 666317621641089594956 20 8 = some (178797862552212677736, 26, 8) := by decide +kernel
private theorem mid_g4_c8 : checkGrhMidChunk 4 77 E4_HI ONE_M_EM4_HI EM4_2_HI EM2_4_LO SharedDataInternal.sharedGrid4.bins 32 427 178797862552212677736 26 8 = some (532988916441007513331, 29, 8) := by decide +kernel

theorem check_sharedGrid4_mid :
    checkGrhMidRange 4 77 458 E4_HI ONE_M_EM4_HI EM4_2_HI EM2_4_LO
      SharedDataInternal.sharedGrid4.bins = true := by
  unfold checkGrhMidRange
  have h1 := checkGrhMidChunk_add (j' := 77) (ab := 126) rfl rfl mid_g4_c0 mid_g4_c1
  have h2 := checkGrhMidChunk_add (j' := 127) (ab := 176) rfl rfl h1 mid_g4_c2
  have h3 := checkGrhMidChunk_add (j' := 177) (ab := 226) rfl rfl h2 mid_g4_c3
  have h4 := checkGrhMidChunk_add (j' := 227) (ab := 276) rfl rfl h3 mid_g4_c4
  have h5 := checkGrhMidChunk_add (j' := 277) (ab := 326) rfl rfl h4 mid_g4_c5
  have h6 := checkGrhMidChunk_add (j' := 327) (ab := 376) rfl rfl h5 mid_g4_c6
  have h7 := checkGrhMidChunk_add (j' := 377) (ab := 426) rfl rfl h6 mid_g4_c7
  have h8 := checkGrhMidChunk_add (j' := 427) (ab := 458) rfl rfl h7 mid_g4_c8
  rw [h8]; rfl

-- 3. `sharedGrid2`: `j ∈ [39, 236]` (`198` bins, `u ∈ [19, 118]`)
private theorem mid_g2_c0 : checkGrhMidChunk 2 39 E2_HI ONE_M_EM2_HI EM4_1_HI EM2_2_LO SharedDataInternal.sharedGrid2.bins 38 1 M20 (-20) M20 = some (178482300963187261154, (-12), 7485182988770061) := by decide +kernel
private theorem mid_g2_c1 : checkGrhMidChunk 2 39 E2_HI ONE_M_EM2_HI EM4_1_HI EM2_2_LO SharedDataInternal.sharedGrid2.bins 50 39 178482300963187261154 (-12) 7485182988770061 = some (128516001143593083271, (-1), 27894680930) := by decide +kernel
private theorem mid_g2_c2 : checkGrhMidChunk 2 39 E2_HI ONE_M_EM2_HI EM4_1_HI EM2_2_LO SharedDataInternal.sharedGrid2.bins 50 89 128516001143593083271 (-1) 27894680930 = some (925378172558778765810, 9, 103956) := by decide +kernel
private theorem mid_g2_c3 : checkGrhMidChunk 2 39 E2_HI ONE_M_EM2_HI EM4_1_HI EM2_2_LO SharedDataInternal.sharedGrid2.bins 50 139 925378172558778765810 9 103956 = some (666317621641089589096, 20, 4) := by decide +kernel
private theorem mid_g2_c4 : checkGrhMidChunk 2 39 E2_HI ONE_M_EM2_HI EM4_1_HI EM2_2_LO SharedDataInternal.sharedGrid2.bins 48 189 666317621641089589096 20 4 = some (176501688569176560214, 31, 4) := by decide +kernel

theorem check_sharedGrid2_mid :
    checkGrhMidRange 2 39 236 E2_HI ONE_M_EM2_HI EM4_1_HI EM2_2_LO
      SharedDataInternal.sharedGrid2.bins = true := by
  unfold checkGrhMidRange
  have h1 := checkGrhMidChunk_add (j' := 39) (ab := 88) rfl rfl mid_g2_c0 mid_g2_c1
  have h2 := checkGrhMidChunk_add (j' := 89) (ab := 138) rfl rfl h1 mid_g2_c2
  have h3 := checkGrhMidChunk_add (j' := 139) (ab := 188) rfl rfl h2 mid_g2_c3
  have h4 := checkGrhMidChunk_add (j' := 189) (ab := 236) rfl rfl h3 mid_g2_c4
  rw [h4]; rfl

-- 4. `sharedGrid1`: `j ∈ [20, 110]` (`91` bins, `u ∈ [19, 110]`)
private theorem mid_g1_c0 : checkGrhMidChunk 1 20 E1_HI ONE_M_EM1_HI EM2_1_HI EM2_1_LO SharedDataInternal.sharedGrid1.bins 19 1 M20 (-20) M20 = some (178482300963187261151, (-12), 7485182988770060) := by decide +kernel
private theorem mid_g1_c1 : checkGrhMidChunk 1 20 E1_HI ONE_M_EM1_HI EM2_1_HI EM2_1_LO SharedDataInternal.sharedGrid1.bins 50 20 178482300963187261151 (-12) 7485182988770060 = some (925378172558778765780, 9, 103955) := by decide +kernel
private theorem mid_g1_c2 : checkGrhMidChunk 1 20 E1_HI ONE_M_EM1_HI EM2_1_HI EM2_1_LO SharedDataInternal.sharedGrid1.bins 41 70 925378172558778765780 9 103955 = some (592097202766467035764, 27, 2) := by decide +kernel

theorem check_sharedGrid1_mid :
    checkGrhMidRange 1 20 110 E1_HI ONE_M_EM1_HI EM2_1_HI EM2_1_LO
      SharedDataInternal.sharedGrid1.bins = true := by
  unfold checkGrhMidRange
  have h1 := checkGrhMidChunk_add (j' := 20) (ab := 69) rfl rfl mid_g1_c0 mid_g1_c1
  have h2 := checkGrhMidChunk_add (j' := 70) (ab := 110) rfl rfl h1 mid_g1_c2
  rw [h2]; rfl

-- 5. `sharedGridExt1`: `j ∈ [20, 110]` (`91` bins, `u ∈ [19, 110]`)
private theorem mid_g1e_c0 : checkGrhMidChunk 1 20 E1_HI ONE_M_EM1_HI EM2_1_HI EM2_1_LO sharedGridExt1.bins 19 1 M20 (-20) M20 = some (178482300963187261151, (-12), 7485182988770060) := by decide +kernel
private theorem mid_g1e_c1 : checkGrhMidChunk 1 20 E1_HI ONE_M_EM1_HI EM2_1_HI EM2_1_LO sharedGridExt1.bins 50 20 178482300963187261151 (-12) 7485182988770060 = some (925378172558778765780, 9, 103955) := by decide +kernel
private theorem mid_g1e_c2 : checkGrhMidChunk 1 20 E1_HI ONE_M_EM1_HI EM2_1_HI EM2_1_LO sharedGridExt1.bins 41 70 925378172558778765780 9 103955 = some (592097202766467035764, 27, 2) := by decide +kernel

theorem check_sharedGridExt1_mid :
    checkGrhMidRange 1 20 110 E1_HI ONE_M_EM1_HI EM2_1_HI EM2_1_LO
      sharedGridExt1.bins = true := by
  unfold checkGrhMidRange
  have h1 := checkGrhMidChunk_add (j' := 20) (ab := 69) rfl rfl mid_g1e_c0 mid_g1e_c1
  have h2 := checkGrhMidChunk_add (j' := 70) (ab := 110) rfl rfl h1 mid_g1e_c2
  rw [h2]; rfl

end BuchstabSwitchingK2.FiniteSlabs
