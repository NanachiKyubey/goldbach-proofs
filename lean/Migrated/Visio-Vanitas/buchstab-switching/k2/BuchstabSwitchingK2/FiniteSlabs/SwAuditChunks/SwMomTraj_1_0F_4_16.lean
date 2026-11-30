import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_1_0F_4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `27..29`. -/
theorem momStep_1_0F_4_16 :
    mMomLoop 1 1812 4 (mkMMasks 1813) 3 27
      (mUnpackL mq1_0F_4k15r0) (mUnpackL mq1_0F_4k15r1) (mUnpackL mq1_0F_4k15r2) (mUnpackL mq1_0F_4k15r3) =
      some (mUnpackL mq1_0F_4k16r0, mUnpackL mq1_0F_4k16r1, mUnpackL mq1_0F_4k16r2, mUnpackL mq1_0F_4k16r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
