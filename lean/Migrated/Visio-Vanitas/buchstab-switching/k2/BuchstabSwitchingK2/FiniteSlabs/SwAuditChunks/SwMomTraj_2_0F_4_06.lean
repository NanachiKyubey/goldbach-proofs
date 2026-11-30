import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_2_0F_4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `107..167`. -/
theorem momStep_2_0F_4_6 :
    mMomLoop 2 861 4 (mkMMasks 862) 61 107
      (mUnpackL mq2_0F_4k5r0) (mUnpackL mq2_0F_4k5r1) (mUnpackL mq2_0F_4k5r2) (mUnpackL mq2_0F_4k5r3) =
      some (mUnpackL mq2_0F_4k6r0, mUnpackL mq2_0F_4k6r1, mUnpackL mq2_0F_4k6r2, mUnpackL mq2_0F_4k6r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
