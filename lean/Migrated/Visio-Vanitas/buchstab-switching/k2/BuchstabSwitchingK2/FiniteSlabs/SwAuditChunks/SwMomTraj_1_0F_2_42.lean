import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_1_0F_2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `440..482`. -/
theorem momStep_1_0F_2_42 :
    mMomLoop 1 1812 2 (mkMMasks 1813) 43 440
      (mUnpackL mq1_0F_2k41r0) (mUnpackL mq1_0F_2k41r1) (mUnpackL mq1_0F_2k41r2) (mUnpackL mq1_0F_2k41r3) =
      some (mUnpackL mq1_0F_2k42r0, mUnpackL mq1_0F_2k42r1, mUnpackL mq1_0F_2k42r2, mUnpackL mq1_0F_2k42r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
