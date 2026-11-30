import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_1_0F_4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `91..101`. -/
theorem momStep_1_0F_4_27 :
    mMomLoop 1 1812 4 (mkMMasks 1813) 11 91
      (mUnpackL mq1_0F_4k26r0) (mUnpackL mq1_0F_4k26r1) (mUnpackL mq1_0F_4k26r2) (mUnpackL mq1_0F_4k26r3) =
      some (mUnpackL mq1_0F_4k27r0, mUnpackL mq1_0F_4k27r1, mUnpackL mq1_0F_4k27r2, mUnpackL mq1_0F_4k27r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
