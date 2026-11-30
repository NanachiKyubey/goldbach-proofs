import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_2_0F_4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `40..65`. -/
theorem momStep_2_0F_4_4 :
    mMomLoop 2 861 4 (mkMMasks 862) 26 40
      (mUnpackL mq2_0F_4k3r0) (mUnpackL mq2_0F_4k3r1) (mUnpackL mq2_0F_4k3r2) (mUnpackL mq2_0F_4k3r3) =
      some (mUnpackL mq2_0F_4k4r0, mUnpackL mq2_0F_4k4r1, mUnpackL mq2_0F_4k4r2, mUnpackL mq2_0F_4k4r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
