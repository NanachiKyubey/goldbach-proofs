import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_1_0F_2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `46..50`. -/
theorem momStep_1_0F_2_21 :
    mMomLoop 1 1812 2 (mkMMasks 1813) 5 46
      (mUnpackL mq1_0F_2k20r0) (mUnpackL mq1_0F_2k20r1) (mUnpackL mq1_0F_2k20r2) (mUnpackL mq1_0F_2k20r3) =
      some (mUnpackL mq1_0F_2k21r0, mUnpackL mq1_0F_2k21r1, mUnpackL mq1_0F_2k21r2, mUnpackL mq1_0F_2k21r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
