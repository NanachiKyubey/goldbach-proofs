import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGapTrajData1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Gap DP bins `17..18` of `stepInv = 1`, `cap = 1812`. -/
theorem gapStep1_12 :
    bgGapDiagLoop (swBinOf 1) 1812 (mkBgMasks 1812) 2 17
      (bgUnpackL gapP1_11)
      (bgUnpackL gapQ1_11) [] =
      some ((bgUnpackL gapP1_12, bgUnpackL gapQ1_12), gapD1_12) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
