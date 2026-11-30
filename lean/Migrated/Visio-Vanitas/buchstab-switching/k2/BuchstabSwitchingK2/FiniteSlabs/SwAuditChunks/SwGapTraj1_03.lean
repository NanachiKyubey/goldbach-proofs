import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGapTrajData1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Gap DP bins `8..8` of `stepInv = 1`, `cap = 1812`. -/
theorem gapStep1_3 :
    bgGapDiagLoop (swBinOf 1) 1812 (mkBgMasks 1812) 1 8
      (bgUnpackL gapP1_2)
      (bgUnpackL gapQ1_2) [] =
      some ((bgUnpackL gapP1_3, bgUnpackL gapQ1_3), gapD1_3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
