import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_1_0F_4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `529..574`. -/
theorem momStep_1_0F_4_44 :
    mMomLoop 1 1812 4 (mkMMasks 1813) 46 529
      (mUnpackL mq1_0F_4k43r0) (mUnpackL mq1_0F_4k43r1) (mUnpackL mq1_0F_4k43r2) (mUnpackL mq1_0F_4k43r3) =
      some (mUnpackL mq1_0F_4k44r0, mUnpackL mq1_0F_4k44r1, mUnpackL mq1_0F_4k44r2, mUnpackL mq1_0F_4k44r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
