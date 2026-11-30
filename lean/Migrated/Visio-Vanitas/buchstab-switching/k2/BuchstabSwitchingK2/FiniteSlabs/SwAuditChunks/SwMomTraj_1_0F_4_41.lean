import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_1_0F_4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `402..439`. -/
theorem momStep_1_0F_4_41 :
    mMomLoop 1 1812 4 (mkMMasks 1813) 38 402
      (mUnpackL mq1_0F_4k40r0) (mUnpackL mq1_0F_4k40r1) (mUnpackL mq1_0F_4k40r2) (mUnpackL mq1_0F_4k40r3) =
      some (mUnpackL mq1_0F_4k41r0, mUnpackL mq1_0F_4k41r1, mUnpackL mq1_0F_4k41r2, mUnpackL mq1_0F_4k41r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
