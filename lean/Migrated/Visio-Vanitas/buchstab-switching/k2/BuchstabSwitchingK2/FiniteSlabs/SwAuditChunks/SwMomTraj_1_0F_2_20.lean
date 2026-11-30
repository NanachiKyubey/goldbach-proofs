import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajData_1_0F_2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Moment DP bins `41..45`. -/
theorem momStep_1_0F_2_20 :
    mMomLoop 1 1812 2 (mkMMasks 1813) 5 41
      (mUnpackL mq1_0F_2k19r0) (mUnpackL mq1_0F_2k19r1) (mUnpackL mq1_0F_2k19r2) (mUnpackL mq1_0F_2k19r3) =
      some (mUnpackL mq1_0F_2k20r0, mUnpackL mq1_0F_2k20r1, mUnpackL mq1_0F_2k20r2, mUnpackL mq1_0F_2k20r3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
