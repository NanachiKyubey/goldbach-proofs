import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_1_0F_0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `114..127`. -/
theorem momStep_1_0F_0_28 :
    mMomLoop 1 1812 0 (mkMMasks 1813) 14 114
      (mUnpackL mq1_0F_0k27r0) (mUnpackL mq1_0F_0k27r1) (mUnpackL mq1_0F_0k27r2) (mUnpackL mq1_0F_0k27r3) =
      some (mUnpackL mq1_0F_0k28r0, mUnpackL mq1_0F_0k28r1, mUnpackL mq1_0F_0k28r2, mUnpackL mq1_0F_0k28r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
