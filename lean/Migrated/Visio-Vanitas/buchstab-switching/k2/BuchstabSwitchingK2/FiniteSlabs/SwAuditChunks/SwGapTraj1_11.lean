import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGapTrajData1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Gap DP bins `16..16` of `stepInv = 1`, `cap = 1812`. -/
theorem gapStep1_11 :
    bgGapDiagLoop (swBinOf 1) 1812 (mkBgMasks 1812) 1 16
      (bgUnpackL gapP1_10)
      (bgUnpackL gapQ1_10) [] =
      some ((bgUnpackL gapP1_11, bgUnpackL gapQ1_11), gapD1_11) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
