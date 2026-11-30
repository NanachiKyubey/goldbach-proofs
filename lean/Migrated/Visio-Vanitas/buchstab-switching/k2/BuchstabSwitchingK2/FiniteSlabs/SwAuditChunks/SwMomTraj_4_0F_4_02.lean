import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_4_0F_4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `38..92`. -/
theorem momStep_4_0F_4_2 :
    mMomLoop 4 634 4 (mkMMasks 635) 55 38
      (mUnpackL mq4_0F_4k1r0) (mUnpackL mq4_0F_4k1r1) (mUnpackL mq4_0F_4k1r2) (mUnpackL mq4_0F_4k1r3) =
      some (mUnpackL mq4_0F_4k2r0, mUnpackL mq4_0F_4k2r1, mUnpackL mq4_0F_4k2r2, mUnpackL mq4_0F_4k2r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
