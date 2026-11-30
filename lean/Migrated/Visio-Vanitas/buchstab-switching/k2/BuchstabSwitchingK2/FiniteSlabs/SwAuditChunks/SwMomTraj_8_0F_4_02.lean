import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_8_0F_4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `67..102`. -/
theorem momStep_8_0F_4_2 :
    mMomLoop 8 797 4 (mkMMasks 798) 36 67
      (mUnpackL mq8_0F_4k1r0) (mUnpackL mq8_0F_4k1r1) (mUnpackL mq8_0F_4k1r2) (mUnpackL mq8_0F_4k1r3) =
      some (mUnpackL mq8_0F_4k2r0, mUnpackL mq8_0F_4k2r1, mUnpackL mq8_0F_4k2r2, mUnpackL mq8_0F_4k2r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
