import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_1_0F_0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `160..177`. -/
theorem momStep_1_0F_0_31 :
    mMomLoop 1 1812 0 (mkMMasks 1813) 18 160
      (mUnpackL mq1_0F_0k30r0) (mUnpackL mq1_0F_0k30r1) (mUnpackL mq1_0F_0k30r2) (mUnpackL mq1_0F_0k30r3) =
      some (mUnpackL mq1_0F_0k31r0, mUnpackL mq1_0F_0k31r1, mUnpackL mq1_0F_0k31r2, mUnpackL mq1_0F_0k31r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
