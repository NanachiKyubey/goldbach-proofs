import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_1_0F_0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `299..330`. -/
theorem momStep_1_0F_0_37 :
    mMomLoop 1 1812 0 (mkMMasks 1813) 32 299
      (mUnpackL mq1_0F_0k36r0) (mUnpackL mq1_0F_0k36r1) (mUnpackL mq1_0F_0k36r2) (mUnpackL mq1_0F_0k36r3) =
      some (mUnpackL mq1_0F_0k37r0, mUnpackL mq1_0F_0k37r1, mUnpackL mq1_0F_0k37r2, mUnpackL mq1_0F_0k37r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
