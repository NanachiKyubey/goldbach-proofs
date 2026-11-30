import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_1_0F_0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `81..90`. -/
theorem momStep_1_0F_0_25 :
    mMomLoop 1 1812 0 (mkMMasks 1813) 10 81
      (mUnpackL mq1_0F_0k24r0) (mUnpackL mq1_0F_0k24r1) (mUnpackL mq1_0F_0k24r2) (mUnpackL mq1_0F_0k24r3) =
      some (mUnpackL mq1_0F_0k25r0, mUnpackL mq1_0F_0k25r1, mUnpackL mq1_0F_0k25r2, mUnpackL mq1_0F_0k25r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
