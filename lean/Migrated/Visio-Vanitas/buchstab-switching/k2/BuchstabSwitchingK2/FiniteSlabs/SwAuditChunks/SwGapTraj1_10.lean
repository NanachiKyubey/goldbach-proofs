import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGapTrajData1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Gap DP bins `15..15` of `stepInv = 1`, `cap = 1812`. -/
theorem gapStep1_10 :
    bgGapDiagLoop (swBinOf 1) 1812 (mkBgMasks 1812) 1 15
      (bgUnpackL gapP1_9)
      (bgUnpackL gapQ1_9) [] =
      some ((bgUnpackL gapP1_10, bgUnpackL gapQ1_10), gapD1_10) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
