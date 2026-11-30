import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_2_0F_2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `168..253`. -/
theorem momStep_2_0F_2_7 :
    mMomLoop 2 861 2 (mkMMasks 862) 86 168
      (mUnpackL mq2_0F_2k6r0) (mUnpackL mq2_0F_2k6r1) (mUnpackL mq2_0F_2k6r2) (mUnpackL mq2_0F_2k6r3) =
      some (mUnpackL mq2_0F_2k7r0, mUnpackL mq2_0F_2k7r1, mUnpackL mq2_0F_2k7r2, mUnpackL mq2_0F_2k7r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
