import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_1_0F_4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `114..127`. -/
theorem momStep_1_0F_4_29 :
    mMomLoop 1 1812 4 (mkMMasks 1813) 14 114
      (mUnpackL mq1_0F_4k28r0) (mUnpackL mq1_0F_4k28r1) (mUnpackL mq1_0F_4k28r2) (mUnpackL mq1_0F_4k28r3) =
      some (mUnpackL mq1_0F_4k29r0, mUnpackL mq1_0F_4k29r1, mUnpackL mq1_0F_4k29r2, mUnpackL mq1_0F_4k29r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
