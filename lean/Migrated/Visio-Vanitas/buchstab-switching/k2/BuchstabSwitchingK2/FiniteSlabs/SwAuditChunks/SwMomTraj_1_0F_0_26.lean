import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_1_0F_0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `91..101`. -/
theorem momStep_1_0F_0_26 :
    mMomLoop 1 1812 0 (mkMMasks 1813) 11 91
      (mUnpackL mq1_0F_0k25r0) (mUnpackL mq1_0F_0k25r1) (mUnpackL mq1_0F_0k25r2) (mUnpackL mq1_0F_0k25r3) =
      some (mUnpackL mq1_0F_0k26r0, mUnpackL mq1_0F_0k26r1, mUnpackL mq1_0F_0k26r2, mUnpackL mq1_0F_0k26r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
