import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_8_19F_4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `25..87`. -/
theorem momStep_8_19F_4_1 :
    mMomLoop 8 566 4 (mkMMasks 567) 63 25
      (mUnpackL mq8_19F_4k0r0) (mUnpackL mq8_19F_4k0r1) (mUnpackL mq8_19F_4k0r2) (mUnpackL mq8_19F_4k0r3) =
      some (mUnpackL mq8_19F_4k1r0, mUnpackL mq8_19F_4k1r1, mUnpackL mq8_19F_4k1r2, mUnpackL mq8_19F_4k1r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
