import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_1_0F_2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `114..127`. -/
theorem momStep_1_0F_2_29 :
    mMomLoop 1 1812 2 (mkMMasks 1813) 14 114
      (mUnpackL mq1_0F_2k28r0) (mUnpackL mq1_0F_2k28r1) (mUnpackL mq1_0F_2k28r2) (mUnpackL mq1_0F_2k28r3) =
      some (mUnpackL mq1_0F_2k29r0, mUnpackL mq1_0F_2k29r1, mUnpackL mq1_0F_2k29r2, mUnpackL mq1_0F_2k29r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
