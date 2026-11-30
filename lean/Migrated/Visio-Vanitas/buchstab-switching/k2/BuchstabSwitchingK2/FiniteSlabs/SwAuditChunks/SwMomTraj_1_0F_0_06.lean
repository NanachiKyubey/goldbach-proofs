import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_1_0F_0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `12..12`. -/
theorem momStep_1_0F_0_6 :
    mMomLoop 1 1812 0 (mkMMasks 1813) 1 12
      (mUnpackL mq1_0F_0k5r0) (mUnpackL mq1_0F_0k5r1) (mUnpackL mq1_0F_0k5r2) (mUnpackL mq1_0F_0k5r3) =
      some (mUnpackL mq1_0F_0k6r0, mUnpackL mq1_0F_0k6r1, mUnpackL mq1_0F_0k6r2, mUnpackL mq1_0F_0k6r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
