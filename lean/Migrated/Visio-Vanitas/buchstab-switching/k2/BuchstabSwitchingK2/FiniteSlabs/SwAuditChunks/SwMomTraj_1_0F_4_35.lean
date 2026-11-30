import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_1_0F_4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `220..243`. -/
theorem momStep_1_0F_4_35 :
    mMomLoop 1 1812 4 (mkMMasks 1813) 24 220
      (mUnpackL mq1_0F_4k34r0) (mUnpackL mq1_0F_4k34r1) (mUnpackL mq1_0F_4k34r2) (mUnpackL mq1_0F_4k34r3) =
      some (mUnpackL mq1_0F_4k35r0, mUnpackL mq1_0F_4k35r1, mUnpackL mq1_0F_4k35r2, mUnpackL mq1_0F_4k35r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
