import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGapTrajData1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Gap DP bins `25..26` of `stepInv = 1`, `cap = 1812`. -/
theorem gapStep1_16 :
    bgGapDiagLoop (swBinOf 1) 1812 (mkBgMasks 1812) 2 25
      (bgUnpackL gapP1_15)
      (bgUnpackL gapQ1_15) [] =
      some ((bgUnpackL gapP1_16, bgUnpackL gapQ1_16), gapD1_16) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
