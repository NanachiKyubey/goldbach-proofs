import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_4_0F_2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `202..211`. -/
theorem momStep_4_0F_2_4 :
    mMomLoop 4 634 2 (mkMMasks 635) 10 202
      (mUnpackL mq4_0F_2k3r0) (mUnpackL mq4_0F_2k3r1) (mUnpackL mq4_0F_2k3r2) (mUnpackL mq4_0F_2k3r3) =
      some (mUnpackL mq4_0F_2k4r0, mUnpackL mq4_0F_2k4r1, mUnpackL mq4_0F_2k4r2, mUnpackL mq4_0F_2k4r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
