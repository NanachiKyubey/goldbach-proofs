import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_1_0F_0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `1..7`. -/
theorem momStep_1_0F_0_1 :
    mMomLoop 1 1812 0 (mkMMasks 1813) 7 1
      (mUnpackL mq1_0F_0k0r0) (mUnpackL mq1_0F_0k0r1) (mUnpackL mq1_0F_0k0r2) (mUnpackL mq1_0F_0k0r3) =
      some (mUnpackL mq1_0F_0k1r0, mUnpackL mq1_0F_0k1r1, mUnpackL mq1_0F_0k1r2, mUnpackL mq1_0F_0k1r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
