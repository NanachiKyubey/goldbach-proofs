import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_1_0F_4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `33..36`. -/
theorem momStep_1_0F_4_18 :
    mMomLoop 1 1812 4 (mkMMasks 1813) 4 33
      (mUnpackL mq1_0F_4k17r0) (mUnpackL mq1_0F_4k17r1) (mUnpackL mq1_0F_4k17r2) (mUnpackL mq1_0F_4k17r3) =
      some (mUnpackL mq1_0F_4k18r0, mUnpackL mq1_0F_4k18r1, mUnpackL mq1_0F_4k18r2, mUnpackL mq1_0F_4k18r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
