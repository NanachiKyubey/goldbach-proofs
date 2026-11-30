import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_1_0F_4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `15..15`. -/
theorem momStep_1_0F_4_10 :
    mMomLoop 1 1812 4 (mkMMasks 1813) 1 15
      (mUnpackL mq1_0F_4k9r0) (mUnpackL mq1_0F_4k9r1) (mUnpackL mq1_0F_4k9r2) (mUnpackL mq1_0F_4k9r3) =
      some (mUnpackL mq1_0F_4k10r0, mUnpackL mq1_0F_4k10r1, mUnpackL mq1_0F_4k10r2, mUnpackL mq1_0F_4k10r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
