import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_1_0F_4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `22..23`. -/
theorem momStep_1_0F_4_14 :
    mMomLoop 1 1812 4 (mkMMasks 1813) 2 22
      (mUnpackL mq1_0F_4k13r0) (mUnpackL mq1_0F_4k13r1) (mUnpackL mq1_0F_4k13r2) (mUnpackL mq1_0F_4k13r3) =
      some (mUnpackL mq1_0F_4k14r0, mUnpackL mq1_0F_4k14r1, mUnpackL mq1_0F_4k14r2, mUnpackL mq1_0F_4k14r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
