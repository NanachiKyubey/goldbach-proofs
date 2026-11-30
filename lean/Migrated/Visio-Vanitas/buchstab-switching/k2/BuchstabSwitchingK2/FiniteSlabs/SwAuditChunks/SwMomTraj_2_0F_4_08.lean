import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_2_0F_4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `254..286`. -/
theorem momStep_2_0F_4_8 :
    mMomLoop 2 861 4 (mkMMasks 862) 33 254
      (mUnpackL mq2_0F_4k7r0) (mUnpackL mq2_0F_4k7r1) (mUnpackL mq2_0F_4k7r2) (mUnpackL mq2_0F_4k7r3) =
      some (mUnpackL mq2_0F_4k8r0, mUnpackL mq2_0F_4k8r1, mUnpackL mq2_0F_4k8r2, mUnpackL mq2_0F_4k8r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
