import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_1_0F_0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `33..36`. -/
theorem momStep_1_0F_0_17 :
    mMomLoop 1 1812 0 (mkMMasks 1813) 4 33
      (mUnpackL mq1_0F_0k16r0) (mUnpackL mq1_0F_0k16r1) (mUnpackL mq1_0F_0k16r2) (mUnpackL mq1_0F_0k16r3) =
      some (mUnpackL mq1_0F_0k17r0, mUnpackL mq1_0F_0k17r1, mUnpackL mq1_0F_0k17r2, mUnpackL mq1_0F_0k17r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
