import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGapTrajData1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Gap DP bins `12..12` of `stepInv = 1`, `cap = 1812`. -/
theorem gapStep1_7 :
    bgGapDiagLoop (swBinOf 1) 1812 (mkBgMasks 1812) 1 12
      (bgUnpackL gapP1_6)
      (bgUnpackL gapQ1_6) [] =
      some ((bgUnpackL gapP1_7, bgUnpackL gapQ1_7), gapD1_7) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
