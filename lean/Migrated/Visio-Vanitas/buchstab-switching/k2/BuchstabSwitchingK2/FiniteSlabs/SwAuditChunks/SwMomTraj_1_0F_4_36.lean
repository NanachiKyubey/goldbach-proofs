import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_1_0F_4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `244..270`. -/
theorem momStep_1_0F_4_36 :
    mMomLoop 1 1812 4 (mkMMasks 1813) 27 244
      (mUnpackL mq1_0F_4k35r0) (mUnpackL mq1_0F_4k35r1) (mUnpackL mq1_0F_4k35r2) (mUnpackL mq1_0F_4k35r3) =
      some (mUnpackL mq1_0F_4k36r0, mUnpackL mq1_0F_4k36r1, mUnpackL mq1_0F_4k36r2, mUnpackL mq1_0F_4k36r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
