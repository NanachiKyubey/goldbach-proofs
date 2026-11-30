import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_2_0F_4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `1..16`. -/
theorem momStep_2_0F_4_1 :
    mMomLoop 2 861 4 (mkMMasks 862) 16 1
      (mUnpackL mq2_0F_4k0r0) (mUnpackL mq2_0F_4k0r1) (mUnpackL mq2_0F_4k0r2) (mUnpackL mq2_0F_4k0r3) =
      some (mUnpackL mq2_0F_4k1r0, mUnpackL mq2_0F_4k1r1, mUnpackL mq2_0F_4k1r2, mUnpackL mq2_0F_4k1r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
