import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_1_0F_0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `18..19`. -/
theorem momStep_1_0F_0_11 :
    mMomLoop 1 1812 0 (mkMMasks 1813) 2 18
      (mUnpackL mq1_0F_0k10r0) (mUnpackL mq1_0F_0k10r1) (mUnpackL mq1_0F_0k10r2) (mUnpackL mq1_0F_0k10r3) =
      some (mUnpackL mq1_0F_0k11r0, mUnpackL mq1_0F_0k11r1, mUnpackL mq1_0F_0k11r2, mUnpackL mq1_0F_0k11r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
