import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_4_0F_2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `38..92`. -/
theorem momStep_4_0F_2_2 :
    mMomLoop 4 634 2 (mkMMasks 635) 55 38
      (mUnpackL mq4_0F_2k1r0) (mUnpackL mq4_0F_2k1r1) (mUnpackL mq4_0F_2k1r2) (mUnpackL mq4_0F_2k1r3) =
      some (mUnpackL mq4_0F_2k2r0, mUnpackL mq4_0F_2k2r1, mUnpackL mq4_0F_2k2r2, mUnpackL mq4_0F_2k2r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
