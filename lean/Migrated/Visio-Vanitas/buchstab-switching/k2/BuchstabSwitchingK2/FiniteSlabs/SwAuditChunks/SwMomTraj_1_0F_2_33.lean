import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_1_0F_2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `178..197`. -/
theorem momStep_1_0F_2_33 :
    mMomLoop 1 1812 2 (mkMMasks 1813) 20 178
      (mUnpackL mq1_0F_2k32r0) (mUnpackL mq1_0F_2k32r1) (mUnpackL mq1_0F_2k32r2) (mUnpackL mq1_0F_2k32r3) =
      some (mUnpackL mq1_0F_2k33r0, mUnpackL mq1_0F_2k33r1, mUnpackL mq1_0F_2k33r2, mUnpackL mq1_0F_2k33r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
