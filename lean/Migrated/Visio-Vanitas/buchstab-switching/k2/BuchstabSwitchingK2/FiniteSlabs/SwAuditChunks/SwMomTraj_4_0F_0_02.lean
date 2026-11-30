import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_4_0F_0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `55..128`. -/
theorem momStep_4_0F_0_2 :
    mMomLoop 4 634 0 (mkMMasks 635) 74 55
      (mUnpackL mq4_0F_0k1r0) (mUnpackL mq4_0F_0k1r1) (mUnpackL mq4_0F_0k1r2) (mUnpackL mq4_0F_0k1r3) =
      some (mUnpackL mq4_0F_0k2r0, mUnpackL mq4_0F_0k2r1, mUnpackL mq4_0F_0k2r2, mUnpackL mq4_0F_0k2r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
