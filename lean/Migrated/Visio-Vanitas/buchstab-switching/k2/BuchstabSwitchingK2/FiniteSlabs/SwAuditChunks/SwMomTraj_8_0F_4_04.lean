import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_8_0F_4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `174..265`. -/
theorem momStep_8_0F_4_4 :
    mMomLoop 8 797 4 (mkMMasks 798) 92 174
      (mUnpackL mq8_0F_4k3r0) (mUnpackL mq8_0F_4k3r1) (mUnpackL mq8_0F_4k3r2) (mUnpackL mq8_0F_4k3r3) =
      some (mUnpackL mq8_0F_4k4r0, mUnpackL mq8_0F_4k4r1, mUnpackL mq8_0F_4k4r2, mUnpackL mq8_0F_4k4r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
