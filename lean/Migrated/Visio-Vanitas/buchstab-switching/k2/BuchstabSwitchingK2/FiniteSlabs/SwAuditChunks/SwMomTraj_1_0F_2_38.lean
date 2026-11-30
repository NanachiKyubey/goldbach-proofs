import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_1_0F_2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `299..330`. -/
theorem momStep_1_0F_2_38 :
    mMomLoop 1 1812 2 (mkMMasks 1813) 32 299
      (mUnpackL mq1_0F_2k37r0) (mUnpackL mq1_0F_2k37r1) (mUnpackL mq1_0F_2k37r2) (mUnpackL mq1_0F_2k37r3) =
      some (mUnpackL mq1_0F_2k38r0, mUnpackL mq1_0F_2k38r1, mUnpackL mq1_0F_2k38r2, mUnpackL mq1_0F_2k38r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
