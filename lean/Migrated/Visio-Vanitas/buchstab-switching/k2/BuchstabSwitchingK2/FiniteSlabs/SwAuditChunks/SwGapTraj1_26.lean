import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGapTrajData1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Gap DP bins `69..76` of `stepInv = 1`, `cap = 1812`. -/
theorem gapStep1_26 :
    bgGapDiagLoop (swBinOf 1) 1812 (mkBgMasks 1812) 8 69
      (bgUnpackL gapP1_25)
      (bgUnpackL gapQ1_25) [] =
      some ((bgUnpackL gapP1_26, bgUnpackL gapQ1_26), gapD1_26) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
