import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_1_0F_0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `402..439`. -/
theorem momStep_1_0F_0_40 :
    mMomLoop 1 1812 0 (mkMMasks 1813) 38 402
      (mUnpackL mq1_0F_0k39r0) (mUnpackL mq1_0F_0k39r1) (mUnpackL mq1_0F_0k39r2) (mUnpackL mq1_0F_0k39r3) =
      some (mUnpackL mq1_0F_0k40r0, mUnpackL mq1_0F_0k40r1, mUnpackL mq1_0F_0k40r2, mUnpackL mq1_0F_0k40r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
