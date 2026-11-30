import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_1_0F_2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `30..32`. -/
theorem momStep_1_0F_2_17 :
    mMomLoop 1 1812 2 (mkMMasks 1813) 3 30
      (mUnpackL mq1_0F_2k16r0) (mUnpackL mq1_0F_2k16r1) (mUnpackL mq1_0F_2k16r2) (mUnpackL mq1_0F_2k16r3) =
      some (mUnpackL mq1_0F_2k17r0, mUnpackL mq1_0F_2k17r1, mUnpackL mq1_0F_2k17r2, mUnpackL mq1_0F_2k17r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
