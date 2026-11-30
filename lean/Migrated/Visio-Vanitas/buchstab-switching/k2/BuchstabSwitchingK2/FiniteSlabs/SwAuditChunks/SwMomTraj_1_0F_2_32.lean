import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_1_0F_2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `160..177`. -/
theorem momStep_1_0F_2_32 :
    mMomLoop 1 1812 2 (mkMMasks 1813) 18 160
      (mUnpackL mq1_0F_2k31r0) (mUnpackL mq1_0F_2k31r1) (mUnpackL mq1_0F_2k31r2) (mUnpackL mq1_0F_2k31r3) =
      some (mUnpackL mq1_0F_2k32r0, mUnpackL mq1_0F_2k32r1, mUnpackL mq1_0F_2k32r2, mUnpackL mq1_0F_2k32r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
