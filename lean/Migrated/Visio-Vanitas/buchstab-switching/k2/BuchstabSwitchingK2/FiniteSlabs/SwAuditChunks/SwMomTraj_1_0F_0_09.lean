import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_1_0F_0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `15..15`. -/
theorem momStep_1_0F_0_9 :
    mMomLoop 1 1812 0 (mkMMasks 1813) 1 15
      (mUnpackL mq1_0F_0k8r0) (mUnpackL mq1_0F_0k8r1) (mUnpackL mq1_0F_0k8r2) (mUnpackL mq1_0F_0k8r3) =
      some (mUnpackL mq1_0F_0k9r0, mUnpackL mq1_0F_0k9r1, mUnpackL mq1_0F_0k9r2, mUnpackL mq1_0F_0k9r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
