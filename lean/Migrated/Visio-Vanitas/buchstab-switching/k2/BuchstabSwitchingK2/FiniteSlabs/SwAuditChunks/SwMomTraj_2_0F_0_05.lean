import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_2_0F_0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `93..147`. -/
theorem momStep_2_0F_0_5 :
    mMomLoop 2 861 0 (mkMMasks 862) 55 93
      (mUnpackL mq2_0F_0k4r0) (mUnpackL mq2_0F_0k4r1) (mUnpackL mq2_0F_0k4r2) (mUnpackL mq2_0F_0k4r3) =
      some (mUnpackL mq2_0F_0k5r0, mUnpackL mq2_0F_0k5r1, mUnpackL mq2_0F_0k5r2, mUnpackL mq2_0F_0k5r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
