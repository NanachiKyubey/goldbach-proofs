import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_1_0F_4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `271..298`. -/
theorem momStep_1_0F_4_37 :
    mMomLoop 1 1812 4 (mkMMasks 1813) 28 271
      (mUnpackL mq1_0F_4k36r0) (mUnpackL mq1_0F_4k36r1) (mUnpackL mq1_0F_4k36r2) (mUnpackL mq1_0F_4k36r3) =
      some (mUnpackL mq1_0F_4k37r0, mUnpackL mq1_0F_4k37r1, mUnpackL mq1_0F_4k37r2, mUnpackL mq1_0F_4k37r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
