import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_1_0F_2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `64..71`. -/
theorem momStep_1_0F_2_24 :
    mMomLoop 1 1812 2 (mkMMasks 1813) 8 64
      (mUnpackL mq1_0F_2k23r0) (mUnpackL mq1_0F_2k23r1) (mUnpackL mq1_0F_2k23r2) (mUnpackL mq1_0F_2k23r3) =
      some (mUnpackL mq1_0F_2k24r0, mUnpackL mq1_0F_2k24r1, mUnpackL mq1_0F_2k24r2, mUnpackL mq1_0F_2k24r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
