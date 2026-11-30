import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_1_0F_0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `178..197`. -/
theorem momStep_1_0F_0_32 :
    mMomLoop 1 1812 0 (mkMMasks 1813) 20 178
      (mUnpackL mq1_0F_0k31r0) (mUnpackL mq1_0F_0k31r1) (mUnpackL mq1_0F_0k31r2) (mUnpackL mq1_0F_0k31r3) =
      some (mUnpackL mq1_0F_0k32r0, mUnpackL mq1_0F_0k32r1, mUnpackL mq1_0F_0k32r2, mUnpackL mq1_0F_0k32r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
