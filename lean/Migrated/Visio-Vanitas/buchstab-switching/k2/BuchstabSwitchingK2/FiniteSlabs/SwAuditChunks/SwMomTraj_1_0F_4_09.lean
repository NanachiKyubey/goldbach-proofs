import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_1_0F_4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `14..14`. -/
theorem momStep_1_0F_4_9 :
    mMomLoop 1 1812 4 (mkMMasks 1813) 1 14
      (mUnpackL mq1_0F_4k8r0) (mUnpackL mq1_0F_4k8r1) (mUnpackL mq1_0F_4k8r2) (mUnpackL mq1_0F_4k8r3) =
      some (mUnpackL mq1_0F_4k9r0, mUnpackL mq1_0F_4k9r1, mUnpackL mq1_0F_4k9r2, mUnpackL mq1_0F_4k9r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
