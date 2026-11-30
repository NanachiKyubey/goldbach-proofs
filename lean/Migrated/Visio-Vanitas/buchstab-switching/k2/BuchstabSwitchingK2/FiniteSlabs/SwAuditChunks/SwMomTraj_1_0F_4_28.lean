import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_1_0F_4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `102..113`. -/
theorem momStep_1_0F_4_28 :
    mMomLoop 1 1812 4 (mkMMasks 1813) 12 102
      (mUnpackL mq1_0F_4k27r0) (mUnpackL mq1_0F_4k27r1) (mUnpackL mq1_0F_4k27r2) (mUnpackL mq1_0F_4k27r3) =
      some (mUnpackL mq1_0F_4k28r0, mUnpackL mq1_0F_4k28r1, mUnpackL mq1_0F_4k28r2, mUnpackL mq1_0F_4k28r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
