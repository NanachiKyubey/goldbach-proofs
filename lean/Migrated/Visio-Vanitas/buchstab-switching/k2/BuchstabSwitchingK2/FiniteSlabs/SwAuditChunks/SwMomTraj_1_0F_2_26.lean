import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_1_0F_2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `81..90`. -/
theorem momStep_1_0F_2_26 :
    mMomLoop 1 1812 2 (mkMMasks 1813) 10 81
      (mUnpackL mq1_0F_2k25r0) (mUnpackL mq1_0F_2k25r1) (mUnpackL mq1_0F_2k25r2) (mUnpackL mq1_0F_2k25r3) =
      some (mUnpackL mq1_0F_2k26r0, mUnpackL mq1_0F_2k26r1, mUnpackL mq1_0F_2k26r2, mUnpackL mq1_0F_2k26r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
