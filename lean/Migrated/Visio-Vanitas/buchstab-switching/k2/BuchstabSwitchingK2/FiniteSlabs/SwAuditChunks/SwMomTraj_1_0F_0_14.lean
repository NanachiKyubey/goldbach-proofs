import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_1_0F_0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `24..26`. -/
theorem momStep_1_0F_0_14 :
    mMomLoop 1 1812 0 (mkMMasks 1813) 3 24
      (mUnpackL mq1_0F_0k13r0) (mUnpackL mq1_0F_0k13r1) (mUnpackL mq1_0F_0k13r2) (mUnpackL mq1_0F_0k13r3) =
      some (mUnpackL mq1_0F_0k14r0, mUnpackL mq1_0F_0k14r1, mUnpackL mq1_0F_0k14r2, mUnpackL mq1_0F_0k14r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
