import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_1_0F_2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `10..10`. -/
theorem momStep_1_0F_2_5 :
    mMomLoop 1 1812 2 (mkMMasks 1813) 1 10
      (mUnpackL mq1_0F_2k4r0) (mUnpackL mq1_0F_2k4r1) (mUnpackL mq1_0F_2k4r2) (mUnpackL mq1_0F_2k4r3) =
      some (mUnpackL mq1_0F_2k5r0, mUnpackL mq1_0F_2k5r1, mUnpackL mq1_0F_2k5r2, mUnpackL mq1_0F_2k5r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
