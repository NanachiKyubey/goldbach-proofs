import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGapTrajData1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Gap DP bins `23..24` of `stepInv = 1`, `cap = 1812`. -/
theorem gapStep1_15 :
    bgGapDiagLoop (swBinOf 1) 1812 (mkBgMasks 1812) 2 23
      (bgUnpackL gapP1_14)
      (bgUnpackL gapQ1_14) [] =
      some ((bgUnpackL gapP1_15, bgUnpackL gapQ1_15), gapD1_15) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
