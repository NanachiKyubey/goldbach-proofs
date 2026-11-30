import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSoundProfileBins
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

theorem profileLoop_ok_acc (inv128 : Nat → Int) (rt : RTable)
    (fsiQ zf yf yfR : Nat) (aQ bQ : RatQ) (isLin : Bool) (fsiR blkSize invBHi invBLo : Nat) (Ai : QuadCoeff4Nat)
    (cs : Poly7Iv) (ce18 ceUmin18 c2E2Umin18 expAtUmin18 h4fLo h4fHi norm18 : Nat) (pK0Init : List RRow) (rowYfR : RRow)
    (k19R k19Q t1_yf tail_yf sExp1Hi sRem2Lo sRem2Hi sRem3Hi : Nat) (xs0Lo xs0Hi stepXsLo stepXsHi : Int)
    (aDenF bDenF : Nat) (bNumF aNumF : Int) (remSteps j : Nat) (pMax pSp pBlk1 pBlk0 pK0 : List RRow) (exp1 : Nat)
    (blkSt : RemBlkExp) (excMain prevZero tvZero : Nat) (hasZeroA : Bool) (zFirstA zLastA : Nat) (revOut : List QBinOut)
    (okAcc : Bool) :
    (evalProfileFast.loopJ inv128 rt fsiQ zf yf yfR aQ bQ isLin fsiR blkSize invBHi invBLo Ai cs ce18
        ceUmin18 c2E2Umin18 expAtUmin18 h4fLo h4fHi norm18 pK0Init rowYfR k19R k19Q t1_yf tail_yf sExp1Hi
        sRem2Lo sRem2Hi sRem3Hi xs0Lo xs0Hi stepXsLo stepXsHi aDenF bDenF bNumF aNumF remSteps j pMax pSp
        pBlk1 pBlk0 pK0 exp1 blkSt excMain prevZero tvZero hasZeroA zFirstA zLastA revOut okAcc).ok = true
        → okAcc = true := by
  fun_induction evalProfileFast.loopJ inv128 rt fsiQ zf yf yfR aQ bQ isLin fsiR blkSize invBHi invBLo Ai
      cs ce18 ceUmin18 c2E2Umin18 expAtUmin18 h4fLo h4fHi norm18 pK0Init rowYfR k19R k19Q t1_yf tail_yf
      sExp1Hi sRem2Lo sRem2Hi sRem3Hi xs0Lo xs0Hi stepXsLo stepXsHi aDenF bDenF bNumF aNumF remSteps j
      pMax pSp pBlk1 pBlk0 pK0 exp1 blkSt excMain prevZero tvZero hasZeroA zFirstA zLastA revOut okAcc
  · exact id
  · assumption
  all_goals
    rename_i ih
    intro h
    exact ((Bool.and_eq_true _ _).mp (ih h)).1
/-- Indices appended to the medium-prime profile as the q-grid advances. -/
def profileBinRange : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | n + 1, j, yf =>
    if j ≤ yf then j :: profileBinRange n (j + 1) yf else profileBinRange n (j + 1) yf

theorem profileBinRange_eq (remSteps j yf : Nat) :
    profileBinRange remSteps j yf = List.range' j (min remSteps (yf + 1 - j)) := by
  induction remSteps generalizing j with
  | zero => simp [profileBinRange]
  | succ n ih =>
    by_cases h : j ≤ yf
    · have heq : min (n + 1) (yf + 1 - j) = min n (yf + 1 - (j + 1)) + 1 := by omega
      rw [profileBinRange, ite_eq_left h, heq, List.range'_succ, ih]
    · have heq : yf + 1 - j = 0 := by omega
      have heq' : yf + 1 - (j + 1) = 0 := by omega
      simp [profileBinRange, h, ih, heq, heq']

theorem profileLoop_oneMed_indices (inv128 : Nat → Int) (rt : RTable)
    (fsiQ zf yf yfR : Nat) (aQ bQ : RatQ) (isLin : Bool) (fsiR blkSize invBHi invBLo : Nat) (Ai : QuadCoeff4Nat)
    (cs : Poly7Iv) (ce18 ceUmin18 c2E2Umin18 expAtUmin18 h4fLo h4fHi norm18 : Nat) (pK0Init : List RRow) (rowYfR : RRow)
    (k19R k19Q t1_yf tail_yf sExp1Hi sRem2Lo sRem2Hi sRem3Hi : Nat) (xs0Lo xs0Hi stepXsLo stepXsHi : Int)
    (aDenF bDenF : Nat) (bNumF aNumF : Int) (remSteps j : Nat) (pMax pSp pBlk1 pBlk0 pK0 : List RRow) (exp1 : Nat)
    (blkSt : RemBlkExp) (excMain prevZero tvZero : Nat) (hasZeroA : Bool) (zFirstA zLastA : Nat) (revOut : List QBinOut)
    (okAcc : Bool) :
    (evalProfileFast.loopJ inv128 rt fsiQ zf yf yfR aQ bQ isLin fsiR blkSize invBHi invBLo Ai cs ce18
        ceUmin18 c2E2Umin18 expAtUmin18 h4fLo h4fHi norm18 pK0Init rowYfR k19R k19Q t1_yf tail_yf sExp1Hi
        sRem2Lo sRem2Hi sRem3Hi xs0Lo xs0Hi stepXsLo stepXsHi aDenF bDenF bNumF aNumF remSteps j pMax pSp
        pBlk1 pBlk0 pK0 exp1 blkSt excMain prevZero tvZero hasZeroA zFirstA zLastA revOut
        okAcc).oneMed.map QBinOut.j =
      revOut.reverse.map QBinOut.j ++ profileBinRange remSteps j yf := by
  fun_induction evalProfileFast.loopJ inv128 rt fsiQ zf yf yfR aQ bQ isLin fsiR blkSize invBHi invBLo Ai
      cs ce18 ceUmin18 c2E2Umin18 expAtUmin18 h4fLo h4fHi norm18 pK0Init rowYfR k19R k19Q t1_yf tail_yf
      sExp1Hi sRem2Lo sRem2Hi sRem3Hi xs0Lo xs0Hi stepXsLo stepXsHi aDenF bDenF bNumF aNumF remSteps j
      pMax pSp pBlk1 pBlk0 pK0 exp1 blkSt excMain prevZero tvZero hasZeroA zFirstA zLastA revOut okAcc
  · simp only [profileBinRange, List.append_nil]
  · rename_i revOut' ih
    rw [ih]
    dsimp only [revOut']
    rw [profileBinRange]
    split <;> simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.append_assoc, List.cons_append, List.nil_append]
  · rename_i h ih
    rw [ih, profileBinRange, ite_eq_left h]
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.append_assoc, List.cons_append, List.nil_append]
  · rename_i ih
    rw [ih, profileBinRange, ite_eq_right (by assumption)]

/-- Every medium-bin amount is the fixed-point product with its own grid mass. -/
def ProfileBinAmounts (inv128 : Nat → Int) (fsiQ : Nat) (bins : List QBinOut) : Prop :=
  ∀ b ∈ bins, b.amt = mulHiN (gridBinMassBoundsN inv128 fsiQ b.j).2 b.valNoM

private theorem profileLoop_amounts (inv128 : Nat → Int) (rt : RTable)
    (fsiQ zf yf yfR : Nat) (aQ bQ : RatQ) (isLin : Bool) (fsiR blkSize invBHi invBLo : Nat) (Ai : QuadCoeff4Nat)
    (cs : Poly7Iv) (ce18 ceUmin18 c2E2Umin18 expAtUmin18 h4fLo h4fHi norm18 : Nat) (pK0Init : List RRow) (rowYfR : RRow)
    (k19R k19Q t1_yf tail_yf sExp1Hi sRem2Lo sRem2Hi sRem3Hi : Nat) (xs0Lo xs0Hi stepXsLo stepXsHi : Int)
    (aDenF bDenF : Nat) (bNumF aNumF : Int) (remSteps j : Nat) (pMax pSp pBlk1 pBlk0 pK0 : List RRow) (exp1 : Nat)
    (blkSt : RemBlkExp) (excMain prevZero tvZero : Nat) (hasZeroA : Bool) (zFirstA zLastA : Nat) (revOut : List QBinOut)
    (okAcc : Bool) :
    ProfileBinAmounts inv128 fsiQ revOut →
      ProfileBinAmounts inv128 fsiQ (evalProfileFast.loopJ inv128 rt fsiQ zf yf yfR aQ bQ isLin fsiR
          blkSize invBHi invBLo Ai cs ce18 ceUmin18 c2E2Umin18 expAtUmin18 h4fLo h4fHi norm18 pK0Init
          rowYfR k19R k19Q t1_yf tail_yf sExp1Hi sRem2Lo sRem2Hi sRem3Hi xs0Lo xs0Hi stepXsLo stepXsHi
          aDenF bDenF bNumF aNumF remSteps j pMax pSp pBlk1 pBlk0 pK0 exp1 blkSt excMain prevZero tvZero
          hasZeroA zFirstA zLastA revOut okAcc).oneMed := by
  fun_induction evalProfileFast.loopJ inv128 rt fsiQ zf yf yfR aQ bQ isLin fsiR blkSize invBHi invBLo Ai
      cs ce18 ceUmin18 c2E2Umin18 expAtUmin18 h4fLo h4fHi norm18 pK0Init rowYfR k19R k19Q t1_yf tail_yf
      sExp1Hi sRem2Lo sRem2Hi sRem3Hi xs0Lo xs0Hi stepXsLo stepXsHi aDenF bDenF bNumF aNumF remSteps j
      pMax pSp pBlk1 pBlk0 pK0 exp1 blkSt excMain prevZero tvZero hasZeroA zFirstA zLastA revOut okAcc
  · intro hold b hb
    exact hold b (List.mem_reverse.mp hb)
  · rename_i revOut' ih
    intro hold
    apply ih
    dsimp only [revOut']
    split
    · intro b hb
      rcases List.mem_cons.mp hb with heq | htail
      · subst b
        simp only [mulHiN, Nat.mul_zero, Nat.zero_add]
        decide +kernel
      · exact hold b htail
    · exact hold
  · rename_i hgrid diagS pSp₁ pBlk₁ pBlk₀ blkSt₁ offS hstep sJ valNoM amt hj ih
    intro hold
    apply ih
    intro b hb
    rcases List.mem_cons.mp hb with heq | htail
    · subst b
      dsimp only
      rw [hgrid]
    · exact hold b htail
  · rename_i ih
    exact ih

theorem evalProfileFast_amounts (inv128 : Nat → Int) (rt : RTable)
    (fsiQ zf yf yfR : Nat) (aQ bQ zQ yQ : RatQ) :
    ProfileBinAmounts inv128 fsiQ (evalProfileFast inv128 rt fsiQ zf yf yfR aQ bQ zQ yQ).oneMed := by
  let uMax0 := (aQ.sub zQ).sub yQ
  let uMax := if RatQ.lt yQ uMax0 then uMax0 else yQ.add ⟨1, 1⟩
  let delta := (uMax.sub yQ).div (uMax.add yQ)
  by_cases he : (!rt.monoOk || !aQ.isPos || !bQ.isPos || !yQ.isPos || !RatQ.lt delta ⟨1, 1⟩) = true
  · simp only [delta, uMax, uMax0] at he
    simp only [evalProfileFast, he, ↓reduceIte]
    exact fun _ h => False.elim (List.not_mem_nil h)
  · simp only [delta, uMax, uMax0] at he
    simp only [evalProfileFast, he, Bool.false_eq_true, ↓reduceIte]
    apply profileLoop_amounts
    exact fun _ h => False.elim (List.not_mem_nil h)

theorem evalProfileFast_oneMed_indices (inv128 : Nat → Int) (rt : RTable)
    (fsiQ zf yf yfR : Nat) (aQ bQ zQ yQ : RatQ)
    (hok : (evalProfileFast inv128 rt fsiQ zf yf yfR aQ bQ zQ yQ).ok = true) :
    (evalProfileFast inv128 rt fsiQ zf yf yfR aQ bQ zQ yQ).oneMed.map QBinOut.j =
      List.range' (zf + 1) (yf - zf) := by
  let uMax0 := (aQ.sub zQ).sub yQ
  let uMax := if RatQ.lt yQ uMax0 then uMax0 else yQ.add ⟨1, 1⟩
  let delta := (uMax.sub yQ).div (uMax.add yQ)
  by_cases he : (!rt.monoOk || !aQ.isPos || !bQ.isPos || !yQ.isPos || !RatQ.lt delta ⟨1, 1⟩) = true
  · simp only [delta, uMax, uMax0] at he
    simp only [evalProfileFast, he, ↓reduceIte, Bool.false_eq_true] at hok
  · simp only [delta, uMax, uMax0] at he
    simp only [evalProfileFast, he, Bool.false_eq_true, ↓reduceIte]
    rw [profileLoop_oneMed_indices, profileBinRange_eq]
    simp only [List.reverse_nil, List.map_nil, List.nil_append]
    congr 1
    split <;> omega

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
