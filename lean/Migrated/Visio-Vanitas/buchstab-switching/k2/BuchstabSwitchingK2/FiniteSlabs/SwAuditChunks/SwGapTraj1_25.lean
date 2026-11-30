import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGapTrajData1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Gap DP bins `62..68` of `stepInv = 1`, `cap = 1812`. -/
theorem gapStep1_25 :
    bgGapDiagLoop (swBinOf 1) 1812 (mkBgMasks 1812) 7 62
      (bgUnpackL gapP1_24)
      (bgUnpackL gapQ1_24) [] =
      some ((bgUnpackL gapP1_25, bgUnpackL gapQ1_25), gapD1_25) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
