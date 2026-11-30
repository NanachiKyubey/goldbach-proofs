import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajTabsData
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_16_47T_0_00
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_16_47T_0_01
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_16_47T_1_00
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_16_47T_1_01
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_16_47T_2_00
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_16_47T_2_01
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_16_47T_3_00
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_16_47T_3_01
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_16_47T_4_00
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTraj_16_47T_4_01

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

def momFinal_16_47T_0 : Nat × Nat × Nat × Nat :=
  (mUnpackL mq16_47T_0k1r0, mUnpackL mq16_47T_0k1r1, mUnpackL mq16_47T_0k1r2, mUnpackL mq16_47T_0k1r3)

theorem momTraj_16_47T_0 :
    (do let (b0, b1, d0, d1) ← mInitRows 16 47 true 0 291
        mMomLoop 16 290 0 (mkMMasks 291) 34 63 b0 b1 d0 d1) = some momFinal_16_47T_0 := by
  simp only [Bind.bind, Option.bind, momInit_16_47T_0]
  exact momStep_16_47T_0_1

theorem momTabCheck_16_47T_0 :
    mEvalCheckTree 16 (mEPosStep 16 0) mq16_47T_0k1r0 mq16_47T_0k1r2 (momPrincArr 16 47 true 0)
      momTab_16_47T_0 291 0 SwSci18.one = true := by
  decide +kernel

theorem momTabEq_16_47T_0 : ∀ k ≤ 290,
    momTab_16_47T_0.get k = some (momEvalPowAt 16 47 true 0 k momFinal_16_47T_0.1 momFinal_16_47T_0.2.2.1) :=
  mEvalCheckTree_sound momTabCheck_16_47T_0

def momFinal_16_47T_1 : Nat × Nat × Nat × Nat :=
  (mUnpackL mq16_47T_1k1r0, mUnpackL mq16_47T_1k1r1, mUnpackL mq16_47T_1k1r2, mUnpackL mq16_47T_1k1r3)

theorem momTraj_16_47T_1 :
    (do let (b0, b1, d0, d1) ← mInitRows 16 47 true 1 291
        mMomLoop 16 290 1 (mkMMasks 291) 34 63 b0 b1 d0 d1) = some momFinal_16_47T_1 := by
  simp only [Bind.bind, Option.bind, momInit_16_47T_1]
  exact momStep_16_47T_1_1

theorem momTabCheck_16_47T_1 :
    mEvalCheckTree 16 (mEPosStep 16 1) mq16_47T_1k1r0 mq16_47T_1k1r2 (momPrincArr 16 47 true 1)
      momTab_16_47T_1 291 0 SwSci18.one = true := by
  decide +kernel

theorem momTabEq_16_47T_1 : ∀ k ≤ 290,
    momTab_16_47T_1.get k = some (momEvalPowAt 16 47 true 1 k momFinal_16_47T_1.1 momFinal_16_47T_1.2.2.1) :=
  mEvalCheckTree_sound momTabCheck_16_47T_1

def momFinal_16_47T_2 : Nat × Nat × Nat × Nat :=
  (mUnpackL mq16_47T_2k1r0, mUnpackL mq16_47T_2k1r1, mUnpackL mq16_47T_2k1r2, mUnpackL mq16_47T_2k1r3)

theorem momTraj_16_47T_2 :
    (do let (b0, b1, d0, d1) ← mInitRows 16 47 true 2 291
        mMomLoop 16 290 2 (mkMMasks 291) 34 63 b0 b1 d0 d1) = some momFinal_16_47T_2 := by
  simp only [Bind.bind, Option.bind, momInit_16_47T_2]
  exact momStep_16_47T_2_1

theorem momTabCheck_16_47T_2 :
    mEvalCheckTree 16 (mEPosStep 16 2) mq16_47T_2k1r0 mq16_47T_2k1r2 (momPrincArr 16 47 true 2)
      momTab_16_47T_2 291 0 SwSci18.one = true := by
  decide +kernel

theorem momTabEq_16_47T_2 : ∀ k ≤ 290,
    momTab_16_47T_2.get k = some (momEvalPowAt 16 47 true 2 k momFinal_16_47T_2.1 momFinal_16_47T_2.2.2.1) :=
  mEvalCheckTree_sound momTabCheck_16_47T_2

def momFinal_16_47T_3 : Nat × Nat × Nat × Nat :=
  (mUnpackL mq16_47T_3k1r0, mUnpackL mq16_47T_3k1r1, mUnpackL mq16_47T_3k1r2, mUnpackL mq16_47T_3k1r3)

theorem momTraj_16_47T_3 :
    (do let (b0, b1, d0, d1) ← mInitRows 16 47 true 3 291
        mMomLoop 16 290 3 (mkMMasks 291) 34 63 b0 b1 d0 d1) = some momFinal_16_47T_3 := by
  simp only [Bind.bind, Option.bind, momInit_16_47T_3]
  exact momStep_16_47T_3_1

theorem momTabCheck_16_47T_3 :
    mEvalCheckTree 16 (mEPosStep 16 3) mq16_47T_3k1r0 mq16_47T_3k1r2 (momPrincArr 16 47 true 3)
      momTab_16_47T_3 291 0 SwSci18.one = true := by
  decide +kernel

theorem momTabEq_16_47T_3 : ∀ k ≤ 290,
    momTab_16_47T_3.get k = some (momEvalPowAt 16 47 true 3 k momFinal_16_47T_3.1 momFinal_16_47T_3.2.2.1) :=
  mEvalCheckTree_sound momTabCheck_16_47T_3

def momFinal_16_47T_4 : Nat × Nat × Nat × Nat :=
  (mUnpackL mq16_47T_4k1r0, mUnpackL mq16_47T_4k1r1, mUnpackL mq16_47T_4k1r2, mUnpackL mq16_47T_4k1r3)

theorem momTraj_16_47T_4 :
    (do let (b0, b1, d0, d1) ← mInitRows 16 47 true 4 291
        mMomLoop 16 290 4 (mkMMasks 291) 34 63 b0 b1 d0 d1) = some momFinal_16_47T_4 := by
  simp only [Bind.bind, Option.bind, momInit_16_47T_4]
  exact momStep_16_47T_4_1

theorem momTabCheck_16_47T_4 :
    mEvalCheckTree 16 (mEPosStep 16 4) mq16_47T_4k1r0 mq16_47T_4k1r2 (momPrincArr 16 47 true 4)
      momTab_16_47T_4 291 0 SwSci18.one = true := by
  decide +kernel

theorem momTabEq_16_47T_4 : ∀ k ≤ 290,
    momTab_16_47T_4.get k = some (momEvalPowAt 16 47 true 4 k momFinal_16_47T_4.1 momFinal_16_47T_4.2.2.1) :=
  mEvalCheckTree_sound momTabCheck_16_47T_4

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
