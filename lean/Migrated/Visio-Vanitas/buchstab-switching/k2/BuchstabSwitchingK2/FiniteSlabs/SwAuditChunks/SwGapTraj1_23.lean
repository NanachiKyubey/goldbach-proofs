import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGapTrajData1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Gap DP bins `50..55` of `stepInv = 1`, `cap = 1812`. -/
theorem gapStep1_23 :
    bgGapDiagLoop (swBinOf 1) 1812 (mkBgMasks 1812) 6 50
      (bgUnpackL gapP1_22)
      (bgUnpackL gapQ1_22) [] =
      some ((bgUnpackL gapP1_23, bgUnpackL gapQ1_23), gapD1_23) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
