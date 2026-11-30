import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_4_0F_4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `93..201`. -/
theorem momStep_4_0F_4_3 :
    mMomLoop 4 634 4 (mkMMasks 635) 109 93
      (mUnpackL mq4_0F_4k2r0) (mUnpackL mq4_0F_4k2r1) (mUnpackL mq4_0F_4k2r2) (mUnpackL mq4_0F_4k2r3) =
      some (mUnpackL mq4_0F_4k3r0, mUnpackL mq4_0F_4k3r1, mUnpackL mq4_0F_4k3r2, mUnpackL mq4_0F_4k3r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
