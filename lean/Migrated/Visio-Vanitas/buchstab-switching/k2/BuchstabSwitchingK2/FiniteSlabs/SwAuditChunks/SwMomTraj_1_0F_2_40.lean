import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_1_0F_2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `364..401`. -/
theorem momStep_1_0F_2_40 :
    mMomLoop 1 1812 2 (mkMMasks 1813) 38 364
      (mUnpackL mq1_0F_2k39r0) (mUnpackL mq1_0F_2k39r1) (mUnpackL mq1_0F_2k39r2) (mUnpackL mq1_0F_2k39r3) =
      some (mUnpackL mq1_0F_2k40r0, mUnpackL mq1_0F_2k40r1, mUnpackL mq1_0F_2k40r2, mUnpackL mq1_0F_2k40r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
