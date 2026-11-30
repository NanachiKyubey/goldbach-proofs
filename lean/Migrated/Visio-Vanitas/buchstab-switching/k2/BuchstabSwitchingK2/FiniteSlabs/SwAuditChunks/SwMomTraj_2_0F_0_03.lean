import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_2_0F_0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `34..56`. -/
theorem momStep_2_0F_0_3 :
    mMomLoop 2 861 0 (mkMMasks 862) 23 34
      (mUnpackL mq2_0F_0k2r0) (mUnpackL mq2_0F_0k2r1) (mUnpackL mq2_0F_0k2r2) (mUnpackL mq2_0F_0k2r3) =
      some (mUnpackL mq2_0F_0k3r0, mUnpackL mq2_0F_0k3r1, mUnpackL mq2_0F_0k3r2, mUnpackL mq2_0F_0k3r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
