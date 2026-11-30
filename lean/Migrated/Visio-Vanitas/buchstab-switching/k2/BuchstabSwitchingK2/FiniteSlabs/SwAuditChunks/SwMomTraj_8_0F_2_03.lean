import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_8_0F_2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `103..173`. -/
theorem momStep_8_0F_2_3 :
    mMomLoop 8 797 2 (mkMMasks 798) 71 103
      (mUnpackL mq8_0F_2k2r0) (mUnpackL mq8_0F_2k2r1) (mUnpackL mq8_0F_2k2r2) (mUnpackL mq8_0F_2k2r3) =
      some (mUnpackL mq8_0F_2k3r0, mUnpackL mq8_0F_2k3r1, mUnpackL mq8_0F_2k3r2, mUnpackL mq8_0F_2k3r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
