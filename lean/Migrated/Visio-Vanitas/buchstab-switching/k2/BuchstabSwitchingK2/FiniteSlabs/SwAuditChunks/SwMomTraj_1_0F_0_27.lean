import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_1_0F_0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `102..113`. -/
theorem momStep_1_0F_0_27 :
    mMomLoop 1 1812 0 (mkMMasks 1813) 12 102
      (mUnpackL mq1_0F_0k26r0) (mUnpackL mq1_0F_0k26r1) (mUnpackL mq1_0F_0k26r2) (mUnpackL mq1_0F_0k26r3) =
      some (mUnpackL mq1_0F_0k27r0, mUnpackL mq1_0F_0k27r1, mUnpackL mq1_0F_0k27r2, mUnpackL mq1_0F_0k27r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
