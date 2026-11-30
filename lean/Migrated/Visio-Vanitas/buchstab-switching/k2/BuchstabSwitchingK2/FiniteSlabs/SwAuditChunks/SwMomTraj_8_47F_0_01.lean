import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_8_47F_0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `32..95`. -/
theorem momStep_8_47F_0_1 :
    mMomLoop 8 286 0 (mkMMasks 287) 64 32
      (mUnpackL mq8_47F_0k0r0) (mUnpackL mq8_47F_0k0r1) (mUnpackL mq8_47F_0k0r2) (mUnpackL mq8_47F_0k0r3) =
      some (mUnpackL mq8_47F_0k1r0, mUnpackL mq8_47F_0k1r1, mUnpackL mq8_47F_0k1r2, mUnpackL mq8_47F_0k1r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
