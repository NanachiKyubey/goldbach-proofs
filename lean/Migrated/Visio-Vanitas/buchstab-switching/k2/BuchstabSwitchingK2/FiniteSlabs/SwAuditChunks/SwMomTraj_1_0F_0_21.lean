import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_1_0F_0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `51..56`. -/
theorem momStep_1_0F_0_21 :
    mMomLoop 1 1812 0 (mkMMasks 1813) 6 51
      (mUnpackL mq1_0F_0k20r0) (mUnpackL mq1_0F_0k20r1) (mUnpackL mq1_0F_0k20r2) (mUnpackL mq1_0F_0k20r3) =
      some (mUnpackL mq1_0F_0k21r0, mUnpackL mq1_0F_0k21r1, mUnpackL mq1_0F_0k21r2, mUnpackL mq1_0F_0k21r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
