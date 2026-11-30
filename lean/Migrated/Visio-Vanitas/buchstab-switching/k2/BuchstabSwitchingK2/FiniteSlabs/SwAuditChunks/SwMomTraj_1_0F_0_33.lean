import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_1_0F_0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `198..219`. -/
theorem momStep_1_0F_0_33 :
    mMomLoop 1 1812 0 (mkMMasks 1813) 22 198
      (mUnpackL mq1_0F_0k32r0) (mUnpackL mq1_0F_0k32r1) (mUnpackL mq1_0F_0k32r2) (mUnpackL mq1_0F_0k32r3) =
      some (mUnpackL mq1_0F_0k33r0, mUnpackL mq1_0F_0k33r1, mUnpackL mq1_0F_0k33r2, mUnpackL mq1_0F_0k33r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
