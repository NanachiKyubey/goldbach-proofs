import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGapTrajData1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Gap DP bins `427..492` of `stepInv = 1`, `cap = 1812`. -/
theorem gapStep1_41 :
    bgGapDiagLoop (swBinOf 1) 1812 (mkBgMasks 1812) 66 427
      (bgUnpackL gapP1_40)
      (bgUnpackL gapQ1_40) [] =
      some ((bgUnpackL gapP1_41, bgUnpackL gapQ1_41), gapD1_41) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
