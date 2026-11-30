import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_1_0F_4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `575..603`. -/
theorem momStep_1_0F_4_45 :
    mMomLoop 1 1812 4 (mkMMasks 1813) 29 575
      (mUnpackL mq1_0F_4k44r0) (mUnpackL mq1_0F_4k44r1) (mUnpackL mq1_0F_4k44r2) (mUnpackL mq1_0F_4k44r3) =
      some (mUnpackL mq1_0F_4k45r0, mUnpackL mq1_0F_4k45r1, mUnpackL mq1_0F_4k45r2, mUnpackL mq1_0F_4k45r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
