import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajCompose
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_4_0F_0_00
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_4_0F_0_01
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_4_0F_0_02
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_4_0F_0_03
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_4_0F_2_00
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_4_0F_2_01
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_4_0F_2_02
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_4_0F_2_03
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_4_0F_2_04
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_4_0F_4_00
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_4_0F_4_01
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_4_0F_4_02
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_4_0F_4_03
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_4_0F_4_04
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_2_0F_0_00
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_2_0F_0_01
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_2_0F_0_02
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_2_0F_0_03
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_2_0F_0_04
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_2_0F_0_05
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_2_0F_0_06
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_2_0F_0_07
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_2_0F_2_00
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_2_0F_2_01
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_2_0F_2_02
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_2_0F_2_03
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_2_0F_2_04
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_2_0F_2_05
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_2_0F_2_06
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_2_0F_2_07
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_2_0F_2_08
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_2_0F_4_00
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_2_0F_4_01
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_2_0F_4_02
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_2_0F_4_03
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_2_0F_4_04
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_2_0F_4_05
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_2_0F_4_06
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_2_0F_4_07
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_2_0F_4_08

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

def momFinal_4_0F_0 : Nat × Nat × Nat × Nat :=
  (mUnpackL mq4_0F_0k3r0, mUnpackL mq4_0F_0k3r1, mUnpackL mq4_0F_0k3r2, mUnpackL mq4_0F_0k3r3)

theorem momTraj_4_0F_0 :
    (do let (b0, b1, d0, d1) ← mInitRows 4 0 false 0 635
        mMomLoop 4 634 0 (mkMMasks 635) 211 1 b0 b1 d0 d1) = some momFinal_4_0F_0 := by
  have h := momStep_4_0F_0_1
  have h := mMomLoop_add_eq (a := 54) (b := 74) (c := 128) (j := 1) (j2 := 55) rfl rfl h momStep_4_0F_0_2
  have h := mMomLoop_add_eq (a := 128) (b := 83) (c := 211) (j := 1) (j2 := 129) rfl rfl h momStep_4_0F_0_3
  exact mInit_bind_mMomLoop momInit_4_0F_0 h

private def mCur_4_0F_0_1 : SwSci18 := (⟨5540622384393511678, 16⟩ : SwSci18)

private theorem mCurStep_4_0F_0_0 :
    mEPosIter (mEPosStep 4 0) 320 SwSci18.one = mCur_4_0F_0_1 := by
  decide +kernel

private theorem momTabCheck_4_0F_0_s0 :
    mEvalCheckTree 4 (mEPosStep 4 0) mq4_0F_0k3r0 mq4_0F_0k3r2 (momPrincArr 4 0 false 0)
      momTab_4_0F_0 320 0 SwSci18.one = true := by
  decide +kernel

private theorem momTabCheck_4_0F_0_s1 :
    mEvalCheckTree 4 (mEPosStep 4 0) mq4_0F_0k3r0 mq4_0F_0k3r2 (momPrincArr 4 0 false 0)
      momTab_4_0F_0 315 320 mCur_4_0F_0_1 = true := by
  decide +kernel

theorem momTabCheck_4_0F_0 :
    mEvalCheckTree 4 (mEPosStep 4 0) mq4_0F_0k3r0 mq4_0F_0k3r2 (momPrincArr 4 0 false 0)
      momTab_4_0F_0 635 0 SwSci18.one = true := by
  have h := momTabCheck_4_0F_0_s1
  have h := mEvalCheckTree_split_eq 4 (mEPosStep 4 0) mq4_0F_0k3r0 mq4_0F_0k3r2 (momPrincArr 4 0 false 0) momTab_4_0F_0 (a := 320) (b := 315) (c := 635) (k0 := 0) (k1 := 320) rfl rfl mCurStep_4_0F_0_0 momTabCheck_4_0F_0_s0 h
  exact h

theorem momTabEq_4_0F_0 : ∀ k ≤ 634,
    momTab_4_0F_0.get k = some (momEvalPowAt 4 0 false 0 k momFinal_4_0F_0.1 momFinal_4_0F_0.2.2.1) :=
  mEvalCheckTree_sound momTabCheck_4_0F_0

def momFinal_4_0F_2 : Nat × Nat × Nat × Nat :=
  (mUnpackL mq4_0F_2k4r0, mUnpackL mq4_0F_2k4r1, mUnpackL mq4_0F_2k4r2, mUnpackL mq4_0F_2k4r3)

theorem momTraj_4_0F_2 :
    (do let (b0, b1, d0, d1) ← mInitRows 4 0 false 2 635
        mMomLoop 4 634 2 (mkMMasks 635) 211 1 b0 b1 d0 d1) = some momFinal_4_0F_2 := by
  have h := momStep_4_0F_2_1
  have h := mMomLoop_add_eq (a := 37) (b := 55) (c := 92) (j := 1) (j2 := 38) rfl rfl h momStep_4_0F_2_2
  have h := mMomLoop_add_eq (a := 92) (b := 109) (c := 201) (j := 1) (j2 := 93) rfl rfl h momStep_4_0F_2_3
  have h := mMomLoop_add_eq (a := 201) (b := 10) (c := 211) (j := 1) (j2 := 202) rfl rfl h momStep_4_0F_2_4
  exact mInit_bind_mMomLoop momInit_4_0F_2 h

private def mCur_4_0F_2_1 : SwSci18 := (⟨2353852668370200116, (-1)⟩ : SwSci18)

private theorem mCurStep_4_0F_2_0 :
    mEPosIter (mEPosStep 4 2) 320 SwSci18.one = mCur_4_0F_2_1 := by
  decide +kernel

private theorem momTabCheck_4_0F_2_s0 :
    mEvalCheckTree 4 (mEPosStep 4 2) mq4_0F_2k4r0 mq4_0F_2k4r2 (momPrincArr 4 0 false 2)
      momTab_4_0F_2 320 0 SwSci18.one = true := by
  decide +kernel

private theorem momTabCheck_4_0F_2_s1 :
    mEvalCheckTree 4 (mEPosStep 4 2) mq4_0F_2k4r0 mq4_0F_2k4r2 (momPrincArr 4 0 false 2)
      momTab_4_0F_2 315 320 mCur_4_0F_2_1 = true := by
  decide +kernel

theorem momTabCheck_4_0F_2 :
    mEvalCheckTree 4 (mEPosStep 4 2) mq4_0F_2k4r0 mq4_0F_2k4r2 (momPrincArr 4 0 false 2)
      momTab_4_0F_2 635 0 SwSci18.one = true := by
  have h := momTabCheck_4_0F_2_s1
  have h := mEvalCheckTree_split_eq 4 (mEPosStep 4 2) mq4_0F_2k4r0 mq4_0F_2k4r2 (momPrincArr 4 0 false 2) momTab_4_0F_2 (a := 320) (b := 315) (c := 635) (k0 := 0) (k1 := 320) rfl rfl mCurStep_4_0F_2_0 momTabCheck_4_0F_2_s0 h
  exact h

theorem momTabEq_4_0F_2 : ∀ k ≤ 634,
    momTab_4_0F_2.get k = some (momEvalPowAt 4 0 false 2 k momFinal_4_0F_2.1 momFinal_4_0F_2.2.2.1) :=
  mEvalCheckTree_sound momTabCheck_4_0F_2

def momFinal_4_0F_4 : Nat × Nat × Nat × Nat :=
  (mUnpackL mq4_0F_4k4r0, mUnpackL mq4_0F_4k4r1, mUnpackL mq4_0F_4k4r2, mUnpackL mq4_0F_4k4r3)

theorem momTraj_4_0F_4 :
    (do let (b0, b1, d0, d1) ← mInitRows 4 0 false 4 635
        mMomLoop 4 634 4 (mkMMasks 635) 211 1 b0 b1 d0 d1) = some momFinal_4_0F_4 := by
  have h := momStep_4_0F_4_1
  have h := mMomLoop_add_eq (a := 37) (b := 55) (c := 92) (j := 1) (j2 := 38) rfl rfl h momStep_4_0F_4_2
  have h := mMomLoop_add_eq (a := 92) (b := 109) (c := 201) (j := 1) (j2 := 93) rfl rfl h momStep_4_0F_4_3
  have h := mMomLoop_add_eq (a := 201) (b := 10) (c := 211) (j := 1) (j2 := 202) rfl rfl h momStep_4_0F_4_4
  exact mInit_bind_mMomLoop momInit_4_0F_4 h

private def mCur_4_0F_4_1 : SwSci18 := (⟨1000000000000000000, (-18)⟩ : SwSci18)

private theorem mCurStep_4_0F_4_0 :
    mEPosIter (mEPosStep 4 4) 320 SwSci18.one = mCur_4_0F_4_1 := by
  decide +kernel

private theorem momTabCheck_4_0F_4_s0 :
    mEvalCheckTree 4 (mEPosStep 4 4) mq4_0F_4k4r0 mq4_0F_4k4r2 (momPrincArr 4 0 false 4)
      momTab_4_0F_4 320 0 SwSci18.one = true := by
  decide +kernel

private theorem momTabCheck_4_0F_4_s1 :
    mEvalCheckTree 4 (mEPosStep 4 4) mq4_0F_4k4r0 mq4_0F_4k4r2 (momPrincArr 4 0 false 4)
      momTab_4_0F_4 315 320 mCur_4_0F_4_1 = true := by
  decide +kernel

theorem momTabCheck_4_0F_4 :
    mEvalCheckTree 4 (mEPosStep 4 4) mq4_0F_4k4r0 mq4_0F_4k4r2 (momPrincArr 4 0 false 4)
      momTab_4_0F_4 635 0 SwSci18.one = true := by
  have h := momTabCheck_4_0F_4_s1
  have h := mEvalCheckTree_split_eq 4 (mEPosStep 4 4) mq4_0F_4k4r0 mq4_0F_4k4r2 (momPrincArr 4 0 false 4) momTab_4_0F_4 (a := 320) (b := 315) (c := 635) (k0 := 0) (k1 := 320) rfl rfl mCurStep_4_0F_4_0 momTabCheck_4_0F_4_s0 h
  exact h

theorem momTabEq_4_0F_4 : ∀ k ≤ 634,
    momTab_4_0F_4.get k = some (momEvalPowAt 4 0 false 4 k momFinal_4_0F_4.1 momFinal_4_0F_4.2.2.1) :=
  mEvalCheckTree_sound momTabCheck_4_0F_4

def momFinal_2_0F_0 : Nat × Nat × Nat × Nat :=
  (mUnpackL mq2_0F_0k7r0, mUnpackL mq2_0F_0k7r1, mUnpackL mq2_0F_0k7r2, mUnpackL mq2_0F_0k7r3)

theorem momTraj_2_0F_0 :
    (do let (b0, b1, d0, d1) ← mInitRows 2 0 false 0 862
        mMomLoop 2 861 0 (mkMMasks 862) 286 1 b0 b1 d0 d1) = some momFinal_2_0F_0 := by
  have h := momStep_2_0F_0_1
  have h := mMomLoop_add_eq (a := 19) (b := 14) (c := 33) (j := 1) (j2 := 20) rfl rfl h momStep_2_0F_0_2
  have h := mMomLoop_add_eq (a := 33) (b := 23) (c := 56) (j := 1) (j2 := 34) rfl rfl h momStep_2_0F_0_3
  have h := mMomLoop_add_eq (a := 56) (b := 36) (c := 92) (j := 1) (j2 := 57) rfl rfl h momStep_2_0F_0_4
  have h := mMomLoop_add_eq (a := 92) (b := 55) (c := 147) (j := 1) (j2 := 93) rfl rfl h momStep_2_0F_0_5
  have h := mMomLoop_add_eq (a := 147) (b := 78) (c := 225) (j := 1) (j2 := 148) rfl rfl h momStep_2_0F_0_6
  have h := mMomLoop_add_eq (a := 225) (b := 61) (c := 286) (j := 1) (j2 := 226) rfl rfl h momStep_2_0F_0_7
  exact mInit_bind_mMomLoop momInit_2_0F_0 h

private def mCur_2_0F_0_1 : SwSci18 := (⟨3069849640644242737, 51⟩ : SwSci18)
private def mCur_2_0F_0_2 : SwSci18 := (⟨9423976816163586356, 120⟩ : SwSci18)

private theorem mCurStep_2_0F_0_0 :
    mEPosIter (mEPosStep 2 0) 320 SwSci18.one = mCur_2_0F_0_1 := by
  decide +kernel

private theorem mCurStep_2_0F_0_1 :
    mEPosIter (mEPosStep 2 0) 320 mCur_2_0F_0_1 = mCur_2_0F_0_2 := by
  decide +kernel

private theorem momTabCheck_2_0F_0_s0 :
    mEvalCheckTree 2 (mEPosStep 2 0) mq2_0F_0k7r0 mq2_0F_0k7r2 (momPrincArr 2 0 false 0)
      momTab_2_0F_0 320 0 SwSci18.one = true := by
  decide +kernel

private theorem momTabCheck_2_0F_0_s1 :
    mEvalCheckTree 2 (mEPosStep 2 0) mq2_0F_0k7r0 mq2_0F_0k7r2 (momPrincArr 2 0 false 0)
      momTab_2_0F_0 320 320 mCur_2_0F_0_1 = true := by
  decide +kernel

private theorem momTabCheck_2_0F_0_s2 :
    mEvalCheckTree 2 (mEPosStep 2 0) mq2_0F_0k7r0 mq2_0F_0k7r2 (momPrincArr 2 0 false 0)
      momTab_2_0F_0 222 640 mCur_2_0F_0_2 = true := by
  decide +kernel

theorem momTabCheck_2_0F_0 :
    mEvalCheckTree 2 (mEPosStep 2 0) mq2_0F_0k7r0 mq2_0F_0k7r2 (momPrincArr 2 0 false 0)
      momTab_2_0F_0 862 0 SwSci18.one = true := by
  have h := momTabCheck_2_0F_0_s2
  have h := mEvalCheckTree_split_eq 2 (mEPosStep 2 0) mq2_0F_0k7r0 mq2_0F_0k7r2 (momPrincArr 2 0 false 0) momTab_2_0F_0 (a := 320) (b := 222) (c := 542) (k0 := 320) (k1 := 640) rfl rfl mCurStep_2_0F_0_1 momTabCheck_2_0F_0_s1 h
  have h := mEvalCheckTree_split_eq 2 (mEPosStep 2 0) mq2_0F_0k7r0 mq2_0F_0k7r2 (momPrincArr 2 0 false 0) momTab_2_0F_0 (a := 320) (b := 542) (c := 862) (k0 := 0) (k1 := 320) rfl rfl mCurStep_2_0F_0_0 momTabCheck_2_0F_0_s0 h
  exact h

theorem momTabEq_2_0F_0 : ∀ k ≤ 861,
    momTab_2_0F_0.get k = some (momEvalPowAt 2 0 false 0 k momFinal_2_0F_0.1 momFinal_2_0F_0.2.2.1) :=
  mEvalCheckTree_sound momTabCheck_2_0F_0

def momFinal_2_0F_2 : Nat × Nat × Nat × Nat :=
  (mUnpackL mq2_0F_2k8r0, mUnpackL mq2_0F_2k8r1, mUnpackL mq2_0F_2k8r2, mUnpackL mq2_0F_2k8r3)

theorem momTraj_2_0F_2 :
    (do let (b0, b1, d0, d1) ← mInitRows 2 0 false 2 862
        mMomLoop 2 861 2 (mkMMasks 862) 286 1 b0 b1 d0 d1) = some momFinal_2_0F_2 := by
  have h := momStep_2_0F_2_1
  have h := mMomLoop_add_eq (a := 16) (b := 7) (c := 23) (j := 1) (j2 := 17) rfl rfl h momStep_2_0F_2_2
  have h := mMomLoop_add_eq (a := 23) (b := 16) (c := 39) (j := 1) (j2 := 24) rfl rfl h momStep_2_0F_2_3
  have h := mMomLoop_add_eq (a := 39) (b := 26) (c := 65) (j := 1) (j2 := 40) rfl rfl h momStep_2_0F_2_4
  have h := mMomLoop_add_eq (a := 65) (b := 41) (c := 106) (j := 1) (j2 := 66) rfl rfl h momStep_2_0F_2_5
  have h := mMomLoop_add_eq (a := 106) (b := 61) (c := 167) (j := 1) (j2 := 107) rfl rfl h momStep_2_0F_2_6
  have h := mMomLoop_add_eq (a := 167) (b := 86) (c := 253) (j := 1) (j2 := 168) rfl rfl h momStep_2_0F_2_7
  have h := mMomLoop_add_eq (a := 253) (b := 33) (c := 286) (j := 1) (j2 := 254) rfl rfl h momStep_2_0F_2_8
  exact mInit_bind_mMomLoop momInit_2_0F_2 h

private def mCur_2_0F_2_1 : SwSci18 := (⟨5540622384393511678, 16⟩ : SwSci18)
private def mCur_2_0F_2_2 : SwSci18 := (⟨3069849640644244280, 51⟩ : SwSci18)

private theorem mCurStep_2_0F_2_0 :
    mEPosIter (mEPosStep 2 2) 320 SwSci18.one = mCur_2_0F_2_1 := by
  decide +kernel

private theorem mCurStep_2_0F_2_1 :
    mEPosIter (mEPosStep 2 2) 320 mCur_2_0F_2_1 = mCur_2_0F_2_2 := by
  decide +kernel

private theorem momTabCheck_2_0F_2_s0 :
    mEvalCheckTree 2 (mEPosStep 2 2) mq2_0F_2k8r0 mq2_0F_2k8r2 (momPrincArr 2 0 false 2)
      momTab_2_0F_2 320 0 SwSci18.one = true := by
  decide +kernel

private theorem momTabCheck_2_0F_2_s1 :
    mEvalCheckTree 2 (mEPosStep 2 2) mq2_0F_2k8r0 mq2_0F_2k8r2 (momPrincArr 2 0 false 2)
      momTab_2_0F_2 320 320 mCur_2_0F_2_1 = true := by
  decide +kernel

private theorem momTabCheck_2_0F_2_s2 :
    mEvalCheckTree 2 (mEPosStep 2 2) mq2_0F_2k8r0 mq2_0F_2k8r2 (momPrincArr 2 0 false 2)
      momTab_2_0F_2 222 640 mCur_2_0F_2_2 = true := by
  decide +kernel

theorem momTabCheck_2_0F_2 :
    mEvalCheckTree 2 (mEPosStep 2 2) mq2_0F_2k8r0 mq2_0F_2k8r2 (momPrincArr 2 0 false 2)
      momTab_2_0F_2 862 0 SwSci18.one = true := by
  have h := momTabCheck_2_0F_2_s2
  have h := mEvalCheckTree_split_eq 2 (mEPosStep 2 2) mq2_0F_2k8r0 mq2_0F_2k8r2 (momPrincArr 2 0 false 2) momTab_2_0F_2 (a := 320) (b := 222) (c := 542) (k0 := 320) (k1 := 640) rfl rfl mCurStep_2_0F_2_1 momTabCheck_2_0F_2_s1 h
  have h := mEvalCheckTree_split_eq 2 (mEPosStep 2 2) mq2_0F_2k8r0 mq2_0F_2k8r2 (momPrincArr 2 0 false 2) momTab_2_0F_2 (a := 320) (b := 542) (c := 862) (k0 := 0) (k1 := 320) rfl rfl mCurStep_2_0F_2_0 momTabCheck_2_0F_2_s0 h
  exact h

theorem momTabEq_2_0F_2 : ∀ k ≤ 861,
    momTab_2_0F_2.get k = some (momEvalPowAt 2 0 false 2 k momFinal_2_0F_2.1 momFinal_2_0F_2.2.2.1) :=
  mEvalCheckTree_sound momTabCheck_2_0F_2

def momFinal_2_0F_4 : Nat × Nat × Nat × Nat :=
  (mUnpackL mq2_0F_4k8r0, mUnpackL mq2_0F_4k8r1, mUnpackL mq2_0F_4k8r2, mUnpackL mq2_0F_4k8r3)

theorem momTraj_2_0F_4 :
    (do let (b0, b1, d0, d1) ← mInitRows 2 0 false 4 862
        mMomLoop 2 861 4 (mkMMasks 862) 286 1 b0 b1 d0 d1) = some momFinal_2_0F_4 := by
  have h := momStep_2_0F_4_1
  have h := mMomLoop_add_eq (a := 16) (b := 7) (c := 23) (j := 1) (j2 := 17) rfl rfl h momStep_2_0F_4_2
  have h := mMomLoop_add_eq (a := 23) (b := 16) (c := 39) (j := 1) (j2 := 24) rfl rfl h momStep_2_0F_4_3
  have h := mMomLoop_add_eq (a := 39) (b := 26) (c := 65) (j := 1) (j2 := 40) rfl rfl h momStep_2_0F_4_4
  have h := mMomLoop_add_eq (a := 65) (b := 41) (c := 106) (j := 1) (j2 := 66) rfl rfl h momStep_2_0F_4_5
  have h := mMomLoop_add_eq (a := 106) (b := 61) (c := 167) (j := 1) (j2 := 107) rfl rfl h momStep_2_0F_4_6
  have h := mMomLoop_add_eq (a := 167) (b := 86) (c := 253) (j := 1) (j2 := 168) rfl rfl h momStep_2_0F_4_7
  have h := mMomLoop_add_eq (a := 253) (b := 33) (c := 286) (j := 1) (j2 := 254) rfl rfl h momStep_2_0F_4_8
  exact mInit_bind_mMomLoop momInit_2_0F_4 h

private def mCur_2_0F_4_1 : SwSci18 := (⟨1000000000000000000, (-18)⟩ : SwSci18)
private def mCur_2_0F_4_2 : SwSci18 := (⟨1000000000000000000, (-18)⟩ : SwSci18)

private theorem mCurStep_2_0F_4_0 :
    mEPosIter (mEPosStep 2 4) 320 SwSci18.one = mCur_2_0F_4_1 := by
  decide +kernel

private theorem mCurStep_2_0F_4_1 :
    mEPosIter (mEPosStep 2 4) 320 mCur_2_0F_4_1 = mCur_2_0F_4_2 := by
  decide +kernel

private theorem momTabCheck_2_0F_4_s0 :
    mEvalCheckTree 2 (mEPosStep 2 4) mq2_0F_4k8r0 mq2_0F_4k8r2 (momPrincArr 2 0 false 4)
      momTab_2_0F_4 320 0 SwSci18.one = true := by
  decide +kernel

private theorem momTabCheck_2_0F_4_s1 :
    mEvalCheckTree 2 (mEPosStep 2 4) mq2_0F_4k8r0 mq2_0F_4k8r2 (momPrincArr 2 0 false 4)
      momTab_2_0F_4 320 320 mCur_2_0F_4_1 = true := by
  decide +kernel

private theorem momTabCheck_2_0F_4_s2 :
    mEvalCheckTree 2 (mEPosStep 2 4) mq2_0F_4k8r0 mq2_0F_4k8r2 (momPrincArr 2 0 false 4)
      momTab_2_0F_4 222 640 mCur_2_0F_4_2 = true := by
  decide +kernel

theorem momTabCheck_2_0F_4 :
    mEvalCheckTree 2 (mEPosStep 2 4) mq2_0F_4k8r0 mq2_0F_4k8r2 (momPrincArr 2 0 false 4)
      momTab_2_0F_4 862 0 SwSci18.one = true := by
  have h := momTabCheck_2_0F_4_s2
  have h := mEvalCheckTree_split_eq 2 (mEPosStep 2 4) mq2_0F_4k8r0 mq2_0F_4k8r2 (momPrincArr 2 0 false 4) momTab_2_0F_4 (a := 320) (b := 222) (c := 542) (k0 := 320) (k1 := 640) rfl rfl mCurStep_2_0F_4_1 momTabCheck_2_0F_4_s1 h
  have h := mEvalCheckTree_split_eq 2 (mEPosStep 2 4) mq2_0F_4k8r0 mq2_0F_4k8r2 (momPrincArr 2 0 false 4) momTab_2_0F_4 (a := 320) (b := 542) (c := 862) (k0 := 0) (k1 := 320) rfl rfl mCurStep_2_0F_4_0 momTabCheck_2_0F_4_s0 h
  exact h

theorem momTabEq_2_0F_4 : ∀ k ≤ 861,
    momTab_2_0F_4.get k = some (momEvalPowAt 2 0 false 4 k momFinal_2_0F_4.1 momFinal_2_0F_4.2.2.1) :=
  mEvalCheckTree_sound momTabCheck_2_0F_4

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
