import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_1_0F_0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `244..270`. -/
theorem momStep_1_0F_0_35 :
    mMomLoop 1 1812 0 (mkMMasks 1813) 27 244
      (mUnpackL mq1_0F_0k34r0) (mUnpackL mq1_0F_0k34r1) (mUnpackL mq1_0F_0k34r2) (mUnpackL mq1_0F_0k34r3) =
      some (mUnpackL mq1_0F_0k35r0, mUnpackL mq1_0F_0k35r1, mUnpackL mq1_0F_0k35r2, mUnpackL mq1_0F_0k35r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
