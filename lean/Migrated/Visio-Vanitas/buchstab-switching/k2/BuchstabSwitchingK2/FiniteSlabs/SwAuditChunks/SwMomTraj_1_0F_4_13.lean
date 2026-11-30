import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_1_0F_4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `20..21`. -/
theorem momStep_1_0F_4_13 :
    mMomLoop 1 1812 4 (mkMMasks 1813) 2 20
      (mUnpackL mq1_0F_4k12r0) (mUnpackL mq1_0F_4k12r1) (mUnpackL mq1_0F_4k12r2) (mUnpackL mq1_0F_4k12r3) =
      some (mUnpackL mq1_0F_4k13r0, mUnpackL mq1_0F_4k13r1, mUnpackL mq1_0F_4k13r2, mUnpackL mq1_0F_4k13r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
