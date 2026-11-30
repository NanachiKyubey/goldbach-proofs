import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_1_0F_4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `13..13`. -/
theorem momStep_1_0F_4_8 :
    mMomLoop 1 1812 4 (mkMMasks 1813) 1 13
      (mUnpackL mq1_0F_4k7r0) (mUnpackL mq1_0F_4k7r1) (mUnpackL mq1_0F_4k7r2) (mUnpackL mq1_0F_4k7r3) =
      some (mUnpackL mq1_0F_4k8r0, mUnpackL mq1_0F_4k8r1, mUnpackL mq1_0F_4k8r2, mUnpackL mq1_0F_4k8r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
