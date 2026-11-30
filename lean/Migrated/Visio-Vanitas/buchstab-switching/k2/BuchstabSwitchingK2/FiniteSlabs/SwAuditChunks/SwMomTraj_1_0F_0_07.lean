import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_1_0F_0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `13..13`. -/
theorem momStep_1_0F_0_7 :
    mMomLoop 1 1812 0 (mkMMasks 1813) 1 13
      (mUnpackL mq1_0F_0k6r0) (mUnpackL mq1_0F_0k6r1) (mUnpackL mq1_0F_0k6r2) (mUnpackL mq1_0F_0k6r3) =
      some (mUnpackL mq1_0F_0k7r0, mUnpackL mq1_0F_0k7r1, mUnpackL mq1_0F_0k7r2, mUnpackL mq1_0F_0k7r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
