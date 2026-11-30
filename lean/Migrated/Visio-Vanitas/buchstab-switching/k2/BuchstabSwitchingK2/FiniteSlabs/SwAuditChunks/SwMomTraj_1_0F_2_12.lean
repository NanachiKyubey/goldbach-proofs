import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_1_0F_2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `18..19`. -/
theorem momStep_1_0F_2_12 :
    mMomLoop 1 1812 2 (mkMMasks 1813) 2 18
      (mUnpackL mq1_0F_2k11r0) (mUnpackL mq1_0F_2k11r1) (mUnpackL mq1_0F_2k11r2) (mUnpackL mq1_0F_2k11r3) =
      some (mUnpackL mq1_0F_2k12r0, mUnpackL mq1_0F_2k12r1, mUnpackL mq1_0F_2k12r2, mUnpackL mq1_0F_2k12r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
