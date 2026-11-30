import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_1_0F_4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `11..11`. -/
theorem momStep_1_0F_4_6 :
    mMomLoop 1 1812 4 (mkMMasks 1813) 1 11
      (mUnpackL mq1_0F_4k5r0) (mUnpackL mq1_0F_4k5r1) (mUnpackL mq1_0F_4k5r2) (mUnpackL mq1_0F_4k5r3) =
      some (mUnpackL mq1_0F_4k6r0, mUnpackL mq1_0F_4k6r1, mUnpackL mq1_0F_4k6r2, mUnpackL mq1_0F_4k6r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
