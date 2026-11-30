import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_1_0F_2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `1..6`. -/
theorem momStep_1_0F_2_1 :
    mMomLoop 1 1812 2 (mkMMasks 1813) 6 1
      (mUnpackL mq1_0F_2k0r0) (mUnpackL mq1_0F_2k0r1) (mUnpackL mq1_0F_2k0r2) (mUnpackL mq1_0F_2k0r3) =
      some (mUnpackL mq1_0F_2k1r0, mUnpackL mq1_0F_2k1r1, mUnpackL mq1_0F_2k1r2, mUnpackL mq1_0F_2k1r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
