import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_1_0F_0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `128..142`. -/
theorem momStep_1_0F_0_29 :
    mMomLoop 1 1812 0 (mkMMasks 1813) 15 128
      (mUnpackL mq1_0F_0k28r0) (mUnpackL mq1_0F_0k28r1) (mUnpackL mq1_0F_0k28r2) (mUnpackL mq1_0F_0k28r3) =
      some (mUnpackL mq1_0F_0k29r0, mUnpackL mq1_0F_0k29r1, mUnpackL mq1_0F_0k29r2, mUnpackL mq1_0F_0k29r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
