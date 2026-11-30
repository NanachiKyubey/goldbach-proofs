import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajTabsData
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_8_47T_0_00
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_8_47T_0_01
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_8_47T_1_00
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_8_47T_1_01
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_8_47T_2_00
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_8_47T_2_01
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_8_47T_3_00
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_8_47T_3_01
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_8_47T_4_00
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_8_47T_4_01
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_8_47F_0_00
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_8_47F_0_01
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_8_47F_1_00
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_8_47F_1_01
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_8_47F_2_00
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_8_47F_2_01
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_8_47F_3_00
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_8_47F_3_01
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_8_47F_4_00
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_8_47F_4_01

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

def momFinal_8_47T_0 : Nat × Nat × Nat × Nat :=
  (mUnpackL mq8_47T_0k1r0, mUnpackL mq8_47T_0k1r1, mUnpackL mq8_47T_0k1r2, mUnpackL mq8_47T_0k1r3)

theorem momTraj_8_47T_0 :
    (do let (b0, b1, d0, d1) ← mInitRows 8 47 true 0 271
        mMomLoop 8 270 0 (mkMMasks 271) 58 32 b0 b1 d0 d1) = some momFinal_8_47T_0 := by
  simp only [Bind.bind, Option.bind, momInit_8_47T_0]
  exact momStep_8_47T_0_1

theorem momTabCheck_8_47T_0 :
    mEvalCheckTree 8 (mEPosStep 8 0) mq8_47T_0k1r0 mq8_47T_0k1r2 (momPrincArr 8 47 true 0)
      momTab_8_47T_0 271 0 SwSci18.one = true := by
  decide +kernel

theorem momTabEq_8_47T_0 : ∀ k ≤ 270,
    momTab_8_47T_0.get k = some (momEvalPowAt 8 47 true 0 k momFinal_8_47T_0.1 momFinal_8_47T_0.2.2.1) :=
  mEvalCheckTree_sound momTabCheck_8_47T_0

def momFinal_8_47T_1 : Nat × Nat × Nat × Nat :=
  (mUnpackL mq8_47T_1k1r0, mUnpackL mq8_47T_1k1r1, mUnpackL mq8_47T_1k1r2, mUnpackL mq8_47T_1k1r3)

theorem momTraj_8_47T_1 :
    (do let (b0, b1, d0, d1) ← mInitRows 8 47 true 1 271
        mMomLoop 8 270 1 (mkMMasks 271) 58 32 b0 b1 d0 d1) = some momFinal_8_47T_1 := by
  simp only [Bind.bind, Option.bind, momInit_8_47T_1]
  exact momStep_8_47T_1_1

theorem momTabCheck_8_47T_1 :
    mEvalCheckTree 8 (mEPosStep 8 1) mq8_47T_1k1r0 mq8_47T_1k1r2 (momPrincArr 8 47 true 1)
      momTab_8_47T_1 271 0 SwSci18.one = true := by
  decide +kernel

theorem momTabEq_8_47T_1 : ∀ k ≤ 270,
    momTab_8_47T_1.get k = some (momEvalPowAt 8 47 true 1 k momFinal_8_47T_1.1 momFinal_8_47T_1.2.2.1) :=
  mEvalCheckTree_sound momTabCheck_8_47T_1

def momFinal_8_47T_2 : Nat × Nat × Nat × Nat :=
  (mUnpackL mq8_47T_2k1r0, mUnpackL mq8_47T_2k1r1, mUnpackL mq8_47T_2k1r2, mUnpackL mq8_47T_2k1r3)

theorem momTraj_8_47T_2 :
    (do let (b0, b1, d0, d1) ← mInitRows 8 47 true 2 271
        mMomLoop 8 270 2 (mkMMasks 271) 58 32 b0 b1 d0 d1) = some momFinal_8_47T_2 := by
  simp only [Bind.bind, Option.bind, momInit_8_47T_2]
  exact momStep_8_47T_2_1

theorem momTabCheck_8_47T_2 :
    mEvalCheckTree 8 (mEPosStep 8 2) mq8_47T_2k1r0 mq8_47T_2k1r2 (momPrincArr 8 47 true 2)
      momTab_8_47T_2 271 0 SwSci18.one = true := by
  decide +kernel

theorem momTabEq_8_47T_2 : ∀ k ≤ 270,
    momTab_8_47T_2.get k = some (momEvalPowAt 8 47 true 2 k momFinal_8_47T_2.1 momFinal_8_47T_2.2.2.1) :=
  mEvalCheckTree_sound momTabCheck_8_47T_2

def momFinal_8_47T_3 : Nat × Nat × Nat × Nat :=
  (mUnpackL mq8_47T_3k1r0, mUnpackL mq8_47T_3k1r1, mUnpackL mq8_47T_3k1r2, mUnpackL mq8_47T_3k1r3)

theorem momTraj_8_47T_3 :
    (do let (b0, b1, d0, d1) ← mInitRows 8 47 true 3 271
        mMomLoop 8 270 3 (mkMMasks 271) 58 32 b0 b1 d0 d1) = some momFinal_8_47T_3 := by
  simp only [Bind.bind, Option.bind, momInit_8_47T_3]
  exact momStep_8_47T_3_1

theorem momTabCheck_8_47T_3 :
    mEvalCheckTree 8 (mEPosStep 8 3) mq8_47T_3k1r0 mq8_47T_3k1r2 (momPrincArr 8 47 true 3)
      momTab_8_47T_3 271 0 SwSci18.one = true := by
  decide +kernel

theorem momTabEq_8_47T_3 : ∀ k ≤ 270,
    momTab_8_47T_3.get k = some (momEvalPowAt 8 47 true 3 k momFinal_8_47T_3.1 momFinal_8_47T_3.2.2.1) :=
  mEvalCheckTree_sound momTabCheck_8_47T_3

def momFinal_8_47T_4 : Nat × Nat × Nat × Nat :=
  (mUnpackL mq8_47T_4k1r0, mUnpackL mq8_47T_4k1r1, mUnpackL mq8_47T_4k1r2, mUnpackL mq8_47T_4k1r3)

theorem momTraj_8_47T_4 :
    (do let (b0, b1, d0, d1) ← mInitRows 8 47 true 4 271
        mMomLoop 8 270 4 (mkMMasks 271) 58 32 b0 b1 d0 d1) = some momFinal_8_47T_4 := by
  simp only [Bind.bind, Option.bind, momInit_8_47T_4]
  exact momStep_8_47T_4_1

theorem momTabCheck_8_47T_4 :
    mEvalCheckTree 8 (mEPosStep 8 4) mq8_47T_4k1r0 mq8_47T_4k1r2 (momPrincArr 8 47 true 4)
      momTab_8_47T_4 271 0 SwSci18.one = true := by
  decide +kernel

theorem momTabEq_8_47T_4 : ∀ k ≤ 270,
    momTab_8_47T_4.get k = some (momEvalPowAt 8 47 true 4 k momFinal_8_47T_4.1 momFinal_8_47T_4.2.2.1) :=
  mEvalCheckTree_sound momTabCheck_8_47T_4

def momFinal_8_47F_0 : Nat × Nat × Nat × Nat :=
  (mUnpackL mq8_47F_0k1r0, mUnpackL mq8_47F_0k1r1, mUnpackL mq8_47F_0k1r2, mUnpackL mq8_47F_0k1r3)

theorem momTraj_8_47F_0 :
    (do let (b0, b1, d0, d1) ← mInitRows 8 47 false 0 287
        mMomLoop 8 286 0 (mkMMasks 287) 64 32 b0 b1 d0 d1) = some momFinal_8_47F_0 := by
  simp only [Bind.bind, Option.bind, momInit_8_47F_0]
  exact momStep_8_47F_0_1

theorem momTabCheck_8_47F_0 :
    mEvalCheckTree 8 (mEPosStep 8 0) mq8_47F_0k1r0 mq8_47F_0k1r2 (momPrincArr 8 47 false 0)
      momTab_8_47F_0 287 0 SwSci18.one = true := by
  decide +kernel

theorem momTabEq_8_47F_0 : ∀ k ≤ 286,
    momTab_8_47F_0.get k = some (momEvalPowAt 8 47 false 0 k momFinal_8_47F_0.1 momFinal_8_47F_0.2.2.1) :=
  mEvalCheckTree_sound momTabCheck_8_47F_0

def momFinal_8_47F_1 : Nat × Nat × Nat × Nat :=
  (mUnpackL mq8_47F_1k1r0, mUnpackL mq8_47F_1k1r1, mUnpackL mq8_47F_1k1r2, mUnpackL mq8_47F_1k1r3)

theorem momTraj_8_47F_1 :
    (do let (b0, b1, d0, d1) ← mInitRows 8 47 false 1 287
        mMomLoop 8 286 1 (mkMMasks 287) 64 32 b0 b1 d0 d1) = some momFinal_8_47F_1 := by
  simp only [Bind.bind, Option.bind, momInit_8_47F_1]
  exact momStep_8_47F_1_1

theorem momTabCheck_8_47F_1 :
    mEvalCheckTree 8 (mEPosStep 8 1) mq8_47F_1k1r0 mq8_47F_1k1r2 (momPrincArr 8 47 false 1)
      momTab_8_47F_1 287 0 SwSci18.one = true := by
  decide +kernel

theorem momTabEq_8_47F_1 : ∀ k ≤ 286,
    momTab_8_47F_1.get k = some (momEvalPowAt 8 47 false 1 k momFinal_8_47F_1.1 momFinal_8_47F_1.2.2.1) :=
  mEvalCheckTree_sound momTabCheck_8_47F_1

def momFinal_8_47F_2 : Nat × Nat × Nat × Nat :=
  (mUnpackL mq8_47F_2k1r0, mUnpackL mq8_47F_2k1r1, mUnpackL mq8_47F_2k1r2, mUnpackL mq8_47F_2k1r3)

theorem momTraj_8_47F_2 :
    (do let (b0, b1, d0, d1) ← mInitRows 8 47 false 2 287
        mMomLoop 8 286 2 (mkMMasks 287) 64 32 b0 b1 d0 d1) = some momFinal_8_47F_2 := by
  simp only [Bind.bind, Option.bind, momInit_8_47F_2]
  exact momStep_8_47F_2_1

theorem momTabCheck_8_47F_2 :
    mEvalCheckTree 8 (mEPosStep 8 2) mq8_47F_2k1r0 mq8_47F_2k1r2 (momPrincArr 8 47 false 2)
      momTab_8_47F_2 287 0 SwSci18.one = true := by
  decide +kernel

theorem momTabEq_8_47F_2 : ∀ k ≤ 286,
    momTab_8_47F_2.get k = some (momEvalPowAt 8 47 false 2 k momFinal_8_47F_2.1 momFinal_8_47F_2.2.2.1) :=
  mEvalCheckTree_sound momTabCheck_8_47F_2

def momFinal_8_47F_3 : Nat × Nat × Nat × Nat :=
  (mUnpackL mq8_47F_3k1r0, mUnpackL mq8_47F_3k1r1, mUnpackL mq8_47F_3k1r2, mUnpackL mq8_47F_3k1r3)

theorem momTraj_8_47F_3 :
    (do let (b0, b1, d0, d1) ← mInitRows 8 47 false 3 287
        mMomLoop 8 286 3 (mkMMasks 287) 64 32 b0 b1 d0 d1) = some momFinal_8_47F_3 := by
  simp only [Bind.bind, Option.bind, momInit_8_47F_3]
  exact momStep_8_47F_3_1

theorem momTabCheck_8_47F_3 :
    mEvalCheckTree 8 (mEPosStep 8 3) mq8_47F_3k1r0 mq8_47F_3k1r2 (momPrincArr 8 47 false 3)
      momTab_8_47F_3 287 0 SwSci18.one = true := by
  decide +kernel

theorem momTabEq_8_47F_3 : ∀ k ≤ 286,
    momTab_8_47F_3.get k = some (momEvalPowAt 8 47 false 3 k momFinal_8_47F_3.1 momFinal_8_47F_3.2.2.1) :=
  mEvalCheckTree_sound momTabCheck_8_47F_3

def momFinal_8_47F_4 : Nat × Nat × Nat × Nat :=
  (mUnpackL mq8_47F_4k1r0, mUnpackL mq8_47F_4k1r1, mUnpackL mq8_47F_4k1r2, mUnpackL mq8_47F_4k1r3)

theorem momTraj_8_47F_4 :
    (do let (b0, b1, d0, d1) ← mInitRows 8 47 false 4 287
        mMomLoop 8 286 4 (mkMMasks 287) 64 32 b0 b1 d0 d1) = some momFinal_8_47F_4 := by
  simp only [Bind.bind, Option.bind, momInit_8_47F_4]
  exact momStep_8_47F_4_1

theorem momTabCheck_8_47F_4 :
    mEvalCheckTree 8 (mEPosStep 8 4) mq8_47F_4k1r0 mq8_47F_4k1r2 (momPrincArr 8 47 false 4)
      momTab_8_47F_4 287 0 SwSci18.one = true := by
  decide +kernel

theorem momTabEq_8_47F_4 : ∀ k ≤ 286,
    momTab_8_47F_4.get k = some (momEvalPowAt 8 47 false 4 k momFinal_8_47F_4.1 momFinal_8_47F_4.2.2.1) :=
  mEvalCheckTree_sound momTabCheck_8_47F_4

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
