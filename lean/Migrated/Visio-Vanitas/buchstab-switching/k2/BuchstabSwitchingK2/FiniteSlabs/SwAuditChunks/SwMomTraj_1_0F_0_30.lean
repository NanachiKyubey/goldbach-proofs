import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_1_0F_0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `143..159`. -/
theorem momStep_1_0F_0_30 :
    mMomLoop 1 1812 0 (mkMMasks 1813) 17 143
      (mUnpackL mq1_0F_0k29r0) (mUnpackL mq1_0F_0k29r1) (mUnpackL mq1_0F_0k29r2) (mUnpackL mq1_0F_0k29r3) =
      some (mUnpackL mq1_0F_0k30r0, mUnpackL mq1_0F_0k30r1, mUnpackL mq1_0F_0k30r2, mUnpackL mq1_0F_0k30r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
