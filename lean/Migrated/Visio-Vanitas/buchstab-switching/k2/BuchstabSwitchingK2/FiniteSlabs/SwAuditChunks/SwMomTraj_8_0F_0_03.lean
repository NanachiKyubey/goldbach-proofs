import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_8_0F_0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `133..218`. -/
theorem momStep_8_0F_0_3 :
    mMomLoop 8 797 0 (mkMMasks 798) 86 133
      (mUnpackL mq8_0F_0k2r0) (mUnpackL mq8_0F_0k2r1) (mUnpackL mq8_0F_0k2r2) (mUnpackL mq8_0F_0k2r3) =
      some (mUnpackL mq8_0F_0k3r0, mUnpackL mq8_0F_0k3r1, mUnpackL mq8_0F_0k3r2, mUnpackL mq8_0F_0k3r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
