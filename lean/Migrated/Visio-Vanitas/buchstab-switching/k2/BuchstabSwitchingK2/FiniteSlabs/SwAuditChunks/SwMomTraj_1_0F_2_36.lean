import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_1_0F_2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `244..270`. -/
theorem momStep_1_0F_2_36 :
    mMomLoop 1 1812 2 (mkMMasks 1813) 27 244
      (mUnpackL mq1_0F_2k35r0) (mUnpackL mq1_0F_2k35r1) (mUnpackL mq1_0F_2k35r2) (mUnpackL mq1_0F_2k35r3) =
      some (mUnpackL mq1_0F_2k36r0, mUnpackL mq1_0F_2k36r1, mUnpackL mq1_0F_2k36r2, mUnpackL mq1_0F_2k36r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
