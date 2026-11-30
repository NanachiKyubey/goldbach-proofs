import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajCompose
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_8_19F_0_00
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_8_19F_0_01
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_8_19F_0_02
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_8_19F_2_00
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_8_19F_2_01
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_8_19F_2_02
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_8_19F_4_00
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_8_19F_4_01
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_8_19F_4_02
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_8_0F_0_00
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_8_0F_0_01
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_8_0F_0_02
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_8_0F_0_03
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_8_0F_0_04
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_8_0F_2_00
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_8_0F_2_01
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_8_0F_2_02
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_8_0F_2_03
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_8_0F_2_04
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_8_0F_4_00
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_8_0F_4_01
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_8_0F_4_02
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_8_0F_4_03
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_8_0F_4_04

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

def momFinal_8_19F_0 : Nat × Nat × Nat × Nat :=
  (mUnpackL mq8_19F_0k2r0, mUnpackL mq8_19F_0k2r1, mUnpackL mq8_19F_0k2r2, mUnpackL mq8_19F_0k2r3)

theorem momTraj_8_19F_0 :
    (do let (b0, b1, d0, d1) ← mInitRows 8 19 false 0 567
        mMomLoop 8 566 0 (mkMMasks 567) 164 25 b0 b1 d0 d1) = some momFinal_8_19F_0 := by
  have h := momStep_8_19F_0_1
  have h := mMomLoop_add_eq (a := 97) (b := 67) (c := 164) (j := 25) (j2 := 122) rfl rfl h momStep_8_19F_0_2
  exact mInit_bind_mMomLoop momInit_8_19F_0 h

private def mCur_8_19F_0_1 : SwSci18 := (⟨2353852668370200116, (-1)⟩ : SwSci18)

private theorem mCurStep_8_19F_0_0 :
    mEPosIter (mEPosStep 8 0) 320 SwSci18.one = mCur_8_19F_0_1 := by
  decide +kernel

private theorem momTabCheck_8_19F_0_s0 :
    mEvalCheckTree 8 (mEPosStep 8 0) mq8_19F_0k2r0 mq8_19F_0k2r2 (momPrincArr 8 19 false 0)
      momTab_8_19F_0 320 0 SwSci18.one = true := by
  decide +kernel

private theorem momTabCheck_8_19F_0_s1 :
    mEvalCheckTree 8 (mEPosStep 8 0) mq8_19F_0k2r0 mq8_19F_0k2r2 (momPrincArr 8 19 false 0)
      momTab_8_19F_0 247 320 mCur_8_19F_0_1 = true := by
  decide +kernel

theorem momTabCheck_8_19F_0 :
    mEvalCheckTree 8 (mEPosStep 8 0) mq8_19F_0k2r0 mq8_19F_0k2r2 (momPrincArr 8 19 false 0)
      momTab_8_19F_0 567 0 SwSci18.one = true := by
  have h := momTabCheck_8_19F_0_s1
  have h := mEvalCheckTree_split_eq 8 (mEPosStep 8 0) mq8_19F_0k2r0 mq8_19F_0k2r2 (momPrincArr 8 19 false 0) momTab_8_19F_0 (a := 320) (b := 247) (c := 567) (k0 := 0) (k1 := 320) rfl rfl mCurStep_8_19F_0_0 momTabCheck_8_19F_0_s0 h
  exact h

theorem momTabEq_8_19F_0 : ∀ k ≤ 566,
    momTab_8_19F_0.get k = some (momEvalPowAt 8 19 false 0 k momFinal_8_19F_0.1 momFinal_8_19F_0.2.2.1) :=
  mEvalCheckTree_sound momTabCheck_8_19F_0

def momFinal_8_19F_2 : Nat × Nat × Nat × Nat :=
  (mUnpackL mq8_19F_2k2r0, mUnpackL mq8_19F_2k2r1, mUnpackL mq8_19F_2k2r2, mUnpackL mq8_19F_2k2r3)

theorem momTraj_8_19F_2 :
    (do let (b0, b1, d0, d1) ← mInitRows 8 19 false 2 567
        mMomLoop 8 566 2 (mkMMasks 567) 164 25 b0 b1 d0 d1) = some momFinal_8_19F_2 := by
  have h := momStep_8_19F_2_1
  have h := mMomLoop_add_eq (a := 63) (b := 101) (c := 164) (j := 25) (j2 := 88) rfl rfl h momStep_8_19F_2_2
  exact mInit_bind_mMomLoop momInit_8_19F_2 h

private def mCur_8_19F_2_1 : SwSci18 := (⟨4851651954097903721, (-10)⟩ : SwSci18)

private theorem mCurStep_8_19F_2_0 :
    mEPosIter (mEPosStep 8 2) 320 SwSci18.one = mCur_8_19F_2_1 := by
  decide +kernel

private theorem momTabCheck_8_19F_2_s0 :
    mEvalCheckTree 8 (mEPosStep 8 2) mq8_19F_2k2r0 mq8_19F_2k2r2 (momPrincArr 8 19 false 2)
      momTab_8_19F_2 320 0 SwSci18.one = true := by
  decide +kernel

private theorem momTabCheck_8_19F_2_s1 :
    mEvalCheckTree 8 (mEPosStep 8 2) mq8_19F_2k2r0 mq8_19F_2k2r2 (momPrincArr 8 19 false 2)
      momTab_8_19F_2 247 320 mCur_8_19F_2_1 = true := by
  decide +kernel

theorem momTabCheck_8_19F_2 :
    mEvalCheckTree 8 (mEPosStep 8 2) mq8_19F_2k2r0 mq8_19F_2k2r2 (momPrincArr 8 19 false 2)
      momTab_8_19F_2 567 0 SwSci18.one = true := by
  have h := momTabCheck_8_19F_2_s1
  have h := mEvalCheckTree_split_eq 8 (mEPosStep 8 2) mq8_19F_2k2r0 mq8_19F_2k2r2 (momPrincArr 8 19 false 2) momTab_8_19F_2 (a := 320) (b := 247) (c := 567) (k0 := 0) (k1 := 320) rfl rfl mCurStep_8_19F_2_0 momTabCheck_8_19F_2_s0 h
  exact h

theorem momTabEq_8_19F_2 : ∀ k ≤ 566,
    momTab_8_19F_2.get k = some (momEvalPowAt 8 19 false 2 k momFinal_8_19F_2.1 momFinal_8_19F_2.2.2.1) :=
  mEvalCheckTree_sound momTabCheck_8_19F_2

def momFinal_8_19F_4 : Nat × Nat × Nat × Nat :=
  (mUnpackL mq8_19F_4k2r0, mUnpackL mq8_19F_4k2r1, mUnpackL mq8_19F_4k2r2, mUnpackL mq8_19F_4k2r3)

theorem momTraj_8_19F_4 :
    (do let (b0, b1, d0, d1) ← mInitRows 8 19 false 4 567
        mMomLoop 8 566 4 (mkMMasks 567) 164 25 b0 b1 d0 d1) = some momFinal_8_19F_4 := by
  have h := momStep_8_19F_4_1
  have h := mMomLoop_add_eq (a := 63) (b := 101) (c := 164) (j := 25) (j2 := 88) rfl rfl h momStep_8_19F_4_2
  exact mInit_bind_mMomLoop momInit_8_19F_4 h

private def mCur_8_19F_4_1 : SwSci18 := (⟨1000000000000000000, (-18)⟩ : SwSci18)

private theorem mCurStep_8_19F_4_0 :
    mEPosIter (mEPosStep 8 4) 320 SwSci18.one = mCur_8_19F_4_1 := by
  decide +kernel

private theorem momTabCheck_8_19F_4_s0 :
    mEvalCheckTree 8 (mEPosStep 8 4) mq8_19F_4k2r0 mq8_19F_4k2r2 (momPrincArr 8 19 false 4)
      momTab_8_19F_4 320 0 SwSci18.one = true := by
  decide +kernel

private theorem momTabCheck_8_19F_4_s1 :
    mEvalCheckTree 8 (mEPosStep 8 4) mq8_19F_4k2r0 mq8_19F_4k2r2 (momPrincArr 8 19 false 4)
      momTab_8_19F_4 247 320 mCur_8_19F_4_1 = true := by
  decide +kernel

theorem momTabCheck_8_19F_4 :
    mEvalCheckTree 8 (mEPosStep 8 4) mq8_19F_4k2r0 mq8_19F_4k2r2 (momPrincArr 8 19 false 4)
      momTab_8_19F_4 567 0 SwSci18.one = true := by
  have h := momTabCheck_8_19F_4_s1
  have h := mEvalCheckTree_split_eq 8 (mEPosStep 8 4) mq8_19F_4k2r0 mq8_19F_4k2r2 (momPrincArr 8 19 false 4) momTab_8_19F_4 (a := 320) (b := 247) (c := 567) (k0 := 0) (k1 := 320) rfl rfl mCurStep_8_19F_4_0 momTabCheck_8_19F_4_s0 h
  exact h

theorem momTabEq_8_19F_4 : ∀ k ≤ 566,
    momTab_8_19F_4.get k = some (momEvalPowAt 8 19 false 4 k momFinal_8_19F_4.1 momFinal_8_19F_4.2.2.1) :=
  mEvalCheckTree_sound momTabCheck_8_19F_4

def momFinal_8_0F_0 : Nat × Nat × Nat × Nat :=
  (mUnpackL mq8_0F_0k4r0, mUnpackL mq8_0F_0k4r1, mUnpackL mq8_0F_0k4r2, mUnpackL mq8_0F_0k4r3)

theorem momTraj_8_0F_0 :
    (do let (b0, b1, d0, d1) ← mInitRows 8 0 false 0 798
        mMomLoop 8 797 0 (mkMMasks 798) 265 1 b0 b1 d0 d1) = some momFinal_8_0F_0 := by
  have h := momStep_8_0F_0_1
  have h := mMomLoop_add_eq (a := 76) (b := 56) (c := 132) (j := 1) (j2 := 77) rfl rfl h momStep_8_0F_0_2
  have h := mMomLoop_add_eq (a := 132) (b := 86) (c := 218) (j := 1) (j2 := 133) rfl rfl h momStep_8_0F_0_3
  have h := mMomLoop_add_eq (a := 218) (b := 47) (c := 265) (j := 1) (j2 := 219) rfl rfl h momStep_8_0F_0_4
  exact mInit_bind_mMomLoop momInit_8_0F_0 h

private def mCur_8_0F_0_1 : SwSci18 := (⟨2353852668370200116, (-1)⟩ : SwSci18)
private def mCur_8_0F_0_2 : SwSci18 := (⟨5540622384393511274, 16⟩ : SwSci18)

private theorem mCurStep_8_0F_0_0 :
    mEPosIter (mEPosStep 8 0) 320 SwSci18.one = mCur_8_0F_0_1 := by
  decide +kernel

private theorem mCurStep_8_0F_0_1 :
    mEPosIter (mEPosStep 8 0) 320 mCur_8_0F_0_1 = mCur_8_0F_0_2 := by
  decide +kernel

private theorem momTabCheck_8_0F_0_s0 :
    mEvalCheckTree 8 (mEPosStep 8 0) mq8_0F_0k4r0 mq8_0F_0k4r2 (momPrincArr 8 0 false 0)
      momTab_8_0F_0 320 0 SwSci18.one = true := by
  decide +kernel

private theorem momTabCheck_8_0F_0_s1 :
    mEvalCheckTree 8 (mEPosStep 8 0) mq8_0F_0k4r0 mq8_0F_0k4r2 (momPrincArr 8 0 false 0)
      momTab_8_0F_0 320 320 mCur_8_0F_0_1 = true := by
  decide +kernel

private theorem momTabCheck_8_0F_0_s2 :
    mEvalCheckTree 8 (mEPosStep 8 0) mq8_0F_0k4r0 mq8_0F_0k4r2 (momPrincArr 8 0 false 0)
      momTab_8_0F_0 158 640 mCur_8_0F_0_2 = true := by
  decide +kernel

theorem momTabCheck_8_0F_0 :
    mEvalCheckTree 8 (mEPosStep 8 0) mq8_0F_0k4r0 mq8_0F_0k4r2 (momPrincArr 8 0 false 0)
      momTab_8_0F_0 798 0 SwSci18.one = true := by
  have h := momTabCheck_8_0F_0_s2
  have h := mEvalCheckTree_split_eq 8 (mEPosStep 8 0) mq8_0F_0k4r0 mq8_0F_0k4r2 (momPrincArr 8 0 false 0) momTab_8_0F_0 (a := 320) (b := 158) (c := 478) (k0 := 320) (k1 := 640) rfl rfl mCurStep_8_0F_0_1 momTabCheck_8_0F_0_s1 h
  have h := mEvalCheckTree_split_eq 8 (mEPosStep 8 0) mq8_0F_0k4r0 mq8_0F_0k4r2 (momPrincArr 8 0 false 0) momTab_8_0F_0 (a := 320) (b := 478) (c := 798) (k0 := 0) (k1 := 320) rfl rfl mCurStep_8_0F_0_0 momTabCheck_8_0F_0_s0 h
  exact h

theorem momTabEq_8_0F_0 : ∀ k ≤ 797,
    momTab_8_0F_0.get k = some (momEvalPowAt 8 0 false 0 k momFinal_8_0F_0.1 momFinal_8_0F_0.2.2.1) :=
  mEvalCheckTree_sound momTabCheck_8_0F_0

def momFinal_8_0F_2 : Nat × Nat × Nat × Nat :=
  (mUnpackL mq8_0F_2k4r0, mUnpackL mq8_0F_2k4r1, mUnpackL mq8_0F_2k4r2, mUnpackL mq8_0F_2k4r3)

theorem momTraj_8_0F_2 :
    (do let (b0, b1, d0, d1) ← mInitRows 8 0 false 2 798
        mMomLoop 8 797 2 (mkMMasks 798) 265 1 b0 b1 d0 d1) = some momFinal_8_0F_2 := by
  have h := momStep_8_0F_2_1
  have h := mMomLoop_add_eq (a := 66) (b := 36) (c := 102) (j := 1) (j2 := 67) rfl rfl h momStep_8_0F_2_2
  have h := mMomLoop_add_eq (a := 102) (b := 71) (c := 173) (j := 1) (j2 := 103) rfl rfl h momStep_8_0F_2_3
  have h := mMomLoop_add_eq (a := 173) (b := 92) (c := 265) (j := 1) (j2 := 174) rfl rfl h momStep_8_0F_2_4
  exact mInit_bind_mMomLoop momInit_8_0F_2 h

private def mCur_8_0F_2_1 : SwSci18 := (⟨4851651954097903721, (-10)⟩ : SwSci18)
private def mCur_8_0F_2_2 : SwSci18 := (⟨2353852668370200770, (-1)⟩ : SwSci18)

private theorem mCurStep_8_0F_2_0 :
    mEPosIter (mEPosStep 8 2) 320 SwSci18.one = mCur_8_0F_2_1 := by
  decide +kernel

private theorem mCurStep_8_0F_2_1 :
    mEPosIter (mEPosStep 8 2) 320 mCur_8_0F_2_1 = mCur_8_0F_2_2 := by
  decide +kernel

private theorem momTabCheck_8_0F_2_s0 :
    mEvalCheckTree 8 (mEPosStep 8 2) mq8_0F_2k4r0 mq8_0F_2k4r2 (momPrincArr 8 0 false 2)
      momTab_8_0F_2 320 0 SwSci18.one = true := by
  decide +kernel

private theorem momTabCheck_8_0F_2_s1 :
    mEvalCheckTree 8 (mEPosStep 8 2) mq8_0F_2k4r0 mq8_0F_2k4r2 (momPrincArr 8 0 false 2)
      momTab_8_0F_2 320 320 mCur_8_0F_2_1 = true := by
  decide +kernel

private theorem momTabCheck_8_0F_2_s2 :
    mEvalCheckTree 8 (mEPosStep 8 2) mq8_0F_2k4r0 mq8_0F_2k4r2 (momPrincArr 8 0 false 2)
      momTab_8_0F_2 158 640 mCur_8_0F_2_2 = true := by
  decide +kernel

theorem momTabCheck_8_0F_2 :
    mEvalCheckTree 8 (mEPosStep 8 2) mq8_0F_2k4r0 mq8_0F_2k4r2 (momPrincArr 8 0 false 2)
      momTab_8_0F_2 798 0 SwSci18.one = true := by
  have h := momTabCheck_8_0F_2_s2
  have h := mEvalCheckTree_split_eq 8 (mEPosStep 8 2) mq8_0F_2k4r0 mq8_0F_2k4r2 (momPrincArr 8 0 false 2) momTab_8_0F_2 (a := 320) (b := 158) (c := 478) (k0 := 320) (k1 := 640) rfl rfl mCurStep_8_0F_2_1 momTabCheck_8_0F_2_s1 h
  have h := mEvalCheckTree_split_eq 8 (mEPosStep 8 2) mq8_0F_2k4r0 mq8_0F_2k4r2 (momPrincArr 8 0 false 2) momTab_8_0F_2 (a := 320) (b := 478) (c := 798) (k0 := 0) (k1 := 320) rfl rfl mCurStep_8_0F_2_0 momTabCheck_8_0F_2_s0 h
  exact h

theorem momTabEq_8_0F_2 : ∀ k ≤ 797,
    momTab_8_0F_2.get k = some (momEvalPowAt 8 0 false 2 k momFinal_8_0F_2.1 momFinal_8_0F_2.2.2.1) :=
  mEvalCheckTree_sound momTabCheck_8_0F_2

def momFinal_8_0F_4 : Nat × Nat × Nat × Nat :=
  (mUnpackL mq8_0F_4k4r0, mUnpackL mq8_0F_4k4r1, mUnpackL mq8_0F_4k4r2, mUnpackL mq8_0F_4k4r3)

theorem momTraj_8_0F_4 :
    (do let (b0, b1, d0, d1) ← mInitRows 8 0 false 4 798
        mMomLoop 8 797 4 (mkMMasks 798) 265 1 b0 b1 d0 d1) = some momFinal_8_0F_4 := by
  have h := momStep_8_0F_4_1
  have h := mMomLoop_add_eq (a := 66) (b := 36) (c := 102) (j := 1) (j2 := 67) rfl rfl h momStep_8_0F_4_2
  have h := mMomLoop_add_eq (a := 102) (b := 71) (c := 173) (j := 1) (j2 := 103) rfl rfl h momStep_8_0F_4_3
  have h := mMomLoop_add_eq (a := 173) (b := 92) (c := 265) (j := 1) (j2 := 174) rfl rfl h momStep_8_0F_4_4
  exact mInit_bind_mMomLoop momInit_8_0F_4 h

private def mCur_8_0F_4_1 : SwSci18 := (⟨1000000000000000000, (-18)⟩ : SwSci18)
private def mCur_8_0F_4_2 : SwSci18 := (⟨1000000000000000000, (-18)⟩ : SwSci18)

private theorem mCurStep_8_0F_4_0 :
    mEPosIter (mEPosStep 8 4) 320 SwSci18.one = mCur_8_0F_4_1 := by
  decide +kernel

private theorem mCurStep_8_0F_4_1 :
    mEPosIter (mEPosStep 8 4) 320 mCur_8_0F_4_1 = mCur_8_0F_4_2 := by
  decide +kernel

private theorem momTabCheck_8_0F_4_s0 :
    mEvalCheckTree 8 (mEPosStep 8 4) mq8_0F_4k4r0 mq8_0F_4k4r2 (momPrincArr 8 0 false 4)
      momTab_8_0F_4 320 0 SwSci18.one = true := by
  decide +kernel

private theorem momTabCheck_8_0F_4_s1 :
    mEvalCheckTree 8 (mEPosStep 8 4) mq8_0F_4k4r0 mq8_0F_4k4r2 (momPrincArr 8 0 false 4)
      momTab_8_0F_4 320 320 mCur_8_0F_4_1 = true := by
  decide +kernel

private theorem momTabCheck_8_0F_4_s2 :
    mEvalCheckTree 8 (mEPosStep 8 4) mq8_0F_4k4r0 mq8_0F_4k4r2 (momPrincArr 8 0 false 4)
      momTab_8_0F_4 158 640 mCur_8_0F_4_2 = true := by
  decide +kernel

theorem momTabCheck_8_0F_4 :
    mEvalCheckTree 8 (mEPosStep 8 4) mq8_0F_4k4r0 mq8_0F_4k4r2 (momPrincArr 8 0 false 4)
      momTab_8_0F_4 798 0 SwSci18.one = true := by
  have h := momTabCheck_8_0F_4_s2
  have h := mEvalCheckTree_split_eq 8 (mEPosStep 8 4) mq8_0F_4k4r0 mq8_0F_4k4r2 (momPrincArr 8 0 false 4) momTab_8_0F_4 (a := 320) (b := 158) (c := 478) (k0 := 320) (k1 := 640) rfl rfl mCurStep_8_0F_4_1 momTabCheck_8_0F_4_s1 h
  have h := mEvalCheckTree_split_eq 8 (mEPosStep 8 4) mq8_0F_4k4r0 mq8_0F_4k4r2 (momPrincArr 8 0 false 4) momTab_8_0F_4 (a := 320) (b := 478) (c := 798) (k0 := 0) (k1 := 320) rfl rfl mCurStep_8_0F_4_0 momTabCheck_8_0F_4_s0 h
  exact h

theorem momTabEq_8_0F_4 : ∀ k ≤ 797,
    momTab_8_0F_4.get k = some (momEvalPowAt 8 0 false 4 k momFinal_8_0F_4.1 momFinal_8_0F_4.2.2.1) :=
  mEvalCheckTree_sound momTabCheck_8_0F_4

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
