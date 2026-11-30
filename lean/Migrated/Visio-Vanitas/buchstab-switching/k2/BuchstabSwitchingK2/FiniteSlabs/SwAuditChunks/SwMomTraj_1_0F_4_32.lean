import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_1_0F_4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `160..177`. -/
theorem momStep_1_0F_4_32 :
    mMomLoop 1 1812 4 (mkMMasks 1813) 18 160
      (mUnpackL mq1_0F_4k31r0) (mUnpackL mq1_0F_4k31r1) (mUnpackL mq1_0F_4k31r2) (mUnpackL mq1_0F_4k31r3) =
      some (mUnpackL mq1_0F_4k32r0, mUnpackL mq1_0F_4k32r1, mUnpackL mq1_0F_4k32r2, mUnpackL mq1_0F_4k32r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
