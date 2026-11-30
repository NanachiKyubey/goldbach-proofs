import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_8_47T_1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `32..89`. -/
theorem momStep_8_47T_1_1 :
    mMomLoop 8 270 1 (mkMMasks 271) 58 32
      (mUnpackL mq8_47T_1k0r0) (mUnpackL mq8_47T_1k0r1) (mUnpackL mq8_47T_1k0r2) (mUnpackL mq8_47T_1k0r3) =
      some (mUnpackL mq8_47T_1k1r0, mUnpackL mq8_47T_1k1r1, mUnpackL mq8_47T_1k1r2, mUnpackL mq8_47T_1k1r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
