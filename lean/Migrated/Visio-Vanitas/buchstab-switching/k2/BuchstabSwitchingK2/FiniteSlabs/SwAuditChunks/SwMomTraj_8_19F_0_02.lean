import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_8_19F_0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `122..188`. -/
theorem momStep_8_19F_0_2 :
    mMomLoop 8 566 0 (mkMMasks 567) 67 122
      (mUnpackL mq8_19F_0k1r0) (mUnpackL mq8_19F_0k1r1) (mUnpackL mq8_19F_0k1r2) (mUnpackL mq8_19F_0k1r3) =
      some (mUnpackL mq8_19F_0k2r0, mUnpackL mq8_19F_0k2r1, mUnpackL mq8_19F_0k2r2, mUnpackL mq8_19F_0k2r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
