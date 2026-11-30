import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_1_0F_4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `72..80`. -/
theorem momStep_1_0F_4_25 :
    mMomLoop 1 1812 4 (mkMMasks 1813) 9 72
      (mUnpackL mq1_0F_4k24r0) (mUnpackL mq1_0F_4k24r1) (mUnpackL mq1_0F_4k24r2) (mUnpackL mq1_0F_4k24r3) =
      some (mUnpackL mq1_0F_4k25r0, mUnpackL mq1_0F_4k25r1, mUnpackL mq1_0F_4k25r2, mUnpackL mq1_0F_4k25r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
