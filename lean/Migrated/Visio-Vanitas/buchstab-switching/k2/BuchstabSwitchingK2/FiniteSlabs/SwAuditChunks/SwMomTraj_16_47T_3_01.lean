import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_16_47T_3

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `63..96`. -/
theorem momStep_16_47T_3_1 :
    mMomLoop 16 290 3 (mkMMasks 291) 34 63
      (mUnpackL mq16_47T_3k0r0) (mUnpackL mq16_47T_3k0r1) (mUnpackL mq16_47T_3k0r2) (mUnpackL mq16_47T_3k0r3) =
      some (mUnpackL mq16_47T_3k1r0, mUnpackL mq16_47T_3k1r1, mUnpackL mq16_47T_3k1r2, mUnpackL mq16_47T_3k1r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
