import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_2_0F_4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `66..106`. -/
theorem momStep_2_0F_4_5 :
    mMomLoop 2 861 4 (mkMMasks 862) 41 66
      (mUnpackL mq2_0F_4k4r0) (mUnpackL mq2_0F_4k4r1) (mUnpackL mq2_0F_4k4r2) (mUnpackL mq2_0F_4k4r3) =
      some (mUnpackL mq2_0F_4k5r0, mUnpackL mq2_0F_4k5r1, mUnpackL mq2_0F_4k5r2, mUnpackL mq2_0F_4k5r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
