import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_4_0F_0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `1..54`. -/
theorem momStep_4_0F_0_1 :
    mMomLoop 4 634 0 (mkMMasks 635) 54 1
      (mUnpackL mq4_0F_0k0r0) (mUnpackL mq4_0F_0k0r1) (mUnpackL mq4_0F_0k0r2) (mUnpackL mq4_0F_0k0r3) =
      some (mUnpackL mq4_0F_0k1r0, mUnpackL mq4_0F_0k1r1, mUnpackL mq4_0F_0k1r2, mUnpackL mq4_0F_0k1r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
