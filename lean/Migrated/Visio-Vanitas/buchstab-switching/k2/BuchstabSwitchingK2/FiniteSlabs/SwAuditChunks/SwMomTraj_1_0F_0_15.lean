import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_1_0F_0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `27..29`. -/
theorem momStep_1_0F_0_15 :
    mMomLoop 1 1812 0 (mkMMasks 1813) 3 27
      (mUnpackL mq1_0F_0k14r0) (mUnpackL mq1_0F_0k14r1) (mUnpackL mq1_0F_0k14r2) (mUnpackL mq1_0F_0k14r3) =
      some (mUnpackL mq1_0F_0k15r0, mUnpackL mq1_0F_0k15r1, mUnpackL mq1_0F_0k15r2, mUnpackL mq1_0F_0k15r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
