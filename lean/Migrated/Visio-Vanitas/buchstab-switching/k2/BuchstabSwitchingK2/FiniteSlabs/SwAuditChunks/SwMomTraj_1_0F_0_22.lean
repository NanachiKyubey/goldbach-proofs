import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_1_0F_0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `57..63`. -/
theorem momStep_1_0F_0_22 :
    mMomLoop 1 1812 0 (mkMMasks 1813) 7 57
      (mUnpackL mq1_0F_0k21r0) (mUnpackL mq1_0F_0k21r1) (mUnpackL mq1_0F_0k21r2) (mUnpackL mq1_0F_0k21r3) =
      some (mUnpackL mq1_0F_0k22r0, mUnpackL mq1_0F_0k22r1, mUnpackL mq1_0F_0k22r2, mUnpackL mq1_0F_0k22r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
