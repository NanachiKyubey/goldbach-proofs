import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_1_0F_4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `9..9`. -/
theorem momStep_1_0F_4_4 :
    mMomLoop 1 1812 4 (mkMMasks 1813) 1 9
      (mUnpackL mq1_0F_4k3r0) (mUnpackL mq1_0F_4k3r1) (mUnpackL mq1_0F_4k3r2) (mUnpackL mq1_0F_4k3r3) =
      some (mUnpackL mq1_0F_4k4r0, mUnpackL mq1_0F_4k4r1, mUnpackL mq1_0F_4k4r2, mUnpackL mq1_0F_4k4r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
