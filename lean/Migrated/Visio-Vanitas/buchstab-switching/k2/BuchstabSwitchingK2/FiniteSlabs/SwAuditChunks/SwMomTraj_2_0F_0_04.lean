import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_2_0F_0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `57..92`. -/
theorem momStep_2_0F_0_4 :
    mMomLoop 2 861 0 (mkMMasks 862) 36 57
      (mUnpackL mq2_0F_0k3r0) (mUnpackL mq2_0F_0k3r1) (mUnpackL mq2_0F_0k3r2) (mUnpackL mq2_0F_0k3r3) =
      some (mUnpackL mq2_0F_0k4r0, mUnpackL mq2_0F_0k4r1, mUnpackL mq2_0F_0k4r2, mUnpackL mq2_0F_0k4r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
