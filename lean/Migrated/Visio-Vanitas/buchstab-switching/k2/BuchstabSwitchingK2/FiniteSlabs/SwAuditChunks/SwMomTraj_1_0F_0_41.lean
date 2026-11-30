import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_1_0F_0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `440..482`. -/
theorem momStep_1_0F_0_41 :
    mMomLoop 1 1812 0 (mkMMasks 1813) 43 440
      (mUnpackL mq1_0F_0k40r0) (mUnpackL mq1_0F_0k40r1) (mUnpackL mq1_0F_0k40r2) (mUnpackL mq1_0F_0k40r3) =
      some (mUnpackL mq1_0F_0k41r0, mUnpackL mq1_0F_0k41r1, mUnpackL mq1_0F_0k41r2, mUnpackL mq1_0F_0k41r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
