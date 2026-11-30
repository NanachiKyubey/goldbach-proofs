import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_8_19F_2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `88..188`. -/
theorem momStep_8_19F_2_2 :
    mMomLoop 8 566 2 (mkMMasks 567) 101 88
      (mUnpackL mq8_19F_2k1r0) (mUnpackL mq8_19F_2k1r1) (mUnpackL mq8_19F_2k1r2) (mUnpackL mq8_19F_2k1r3) =
      some (mUnpackL mq8_19F_2k2r0, mUnpackL mq8_19F_2k2r1, mUnpackL mq8_19F_2k2r2, mUnpackL mq8_19F_2k2r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
