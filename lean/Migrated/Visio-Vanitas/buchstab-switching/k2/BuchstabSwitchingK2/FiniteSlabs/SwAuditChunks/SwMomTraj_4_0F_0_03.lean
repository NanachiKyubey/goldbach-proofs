import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_4_0F_0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `129..211`. -/
theorem momStep_4_0F_0_3 :
    mMomLoop 4 634 0 (mkMMasks 635) 83 129
      (mUnpackL mq4_0F_0k2r0) (mUnpackL mq4_0F_0k2r1) (mUnpackL mq4_0F_0k2r2) (mUnpackL mq4_0F_0k2r3) =
      some (mUnpackL mq4_0F_0k3r0, mUnpackL mq4_0F_0k3r1, mUnpackL mq4_0F_0k3r2, mUnpackL mq4_0F_0k3r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
