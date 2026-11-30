import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_1_0F_2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `483..528`. -/
theorem momStep_1_0F_2_43 :
    mMomLoop 1 1812 2 (mkMMasks 1813) 46 483
      (mUnpackL mq1_0F_2k42r0) (mUnpackL mq1_0F_2k42r1) (mUnpackL mq1_0F_2k42r2) (mUnpackL mq1_0F_2k42r3) =
      some (mUnpackL mq1_0F_2k43r0, mUnpackL mq1_0F_2k43r1, mUnpackL mq1_0F_2k43r2, mUnpackL mq1_0F_2k43r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
