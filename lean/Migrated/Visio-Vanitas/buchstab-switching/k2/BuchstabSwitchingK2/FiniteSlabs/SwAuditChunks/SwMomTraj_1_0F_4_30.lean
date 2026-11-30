import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_1_0F_4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `128..142`. -/
theorem momStep_1_0F_4_30 :
    mMomLoop 1 1812 4 (mkMMasks 1813) 15 128
      (mUnpackL mq1_0F_4k29r0) (mUnpackL mq1_0F_4k29r1) (mUnpackL mq1_0F_4k29r2) (mUnpackL mq1_0F_4k29r3) =
      some (mUnpackL mq1_0F_4k30r0, mUnpackL mq1_0F_4k30r1, mUnpackL mq1_0F_4k30r2, mUnpackL mq1_0F_4k30r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
