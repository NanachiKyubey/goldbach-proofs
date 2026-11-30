import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_1_0F_4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `7..7`. -/
theorem momStep_1_0F_4_2 :
    mMomLoop 1 1812 4 (mkMMasks 1813) 1 7
      (mUnpackL mq1_0F_4k1r0) (mUnpackL mq1_0F_4k1r1) (mUnpackL mq1_0F_4k1r2) (mUnpackL mq1_0F_4k1r3) =
      some (mUnpackL mq1_0F_4k2r0, mUnpackL mq1_0F_4k2r1, mUnpackL mq1_0F_4k2r2, mUnpackL mq1_0F_4k2r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
