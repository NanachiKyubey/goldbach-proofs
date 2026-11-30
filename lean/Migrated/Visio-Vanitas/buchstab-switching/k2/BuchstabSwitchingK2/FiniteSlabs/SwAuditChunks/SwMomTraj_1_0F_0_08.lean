import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_1_0F_0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `14..14`. -/
theorem momStep_1_0F_0_8 :
    mMomLoop 1 1812 0 (mkMMasks 1813) 1 14
      (mUnpackL mq1_0F_0k7r0) (mUnpackL mq1_0F_0k7r1) (mUnpackL mq1_0F_0k7r2) (mUnpackL mq1_0F_0k7r3) =
      some (mUnpackL mq1_0F_0k8r0, mUnpackL mq1_0F_0k8r1, mUnpackL mq1_0F_0k8r2, mUnpackL mq1_0F_0k8r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
