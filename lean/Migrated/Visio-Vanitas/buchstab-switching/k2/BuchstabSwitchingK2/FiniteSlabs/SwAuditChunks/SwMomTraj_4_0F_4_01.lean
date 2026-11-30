import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_4_0F_4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `1..37`. -/
theorem momStep_4_0F_4_1 :
    mMomLoop 4 634 4 (mkMMasks 635) 37 1
      (mUnpackL mq4_0F_4k0r0) (mUnpackL mq4_0F_4k0r1) (mUnpackL mq4_0F_4k0r2) (mUnpackL mq4_0F_4k0r3) =
      some (mUnpackL mq4_0F_4k1r0, mUnpackL mq4_0F_4k1r1, mUnpackL mq4_0F_4k1r2, mUnpackL mq4_0F_4k1r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
