import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGapTrajData1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Gap DP bins `21..22` of `stepInv = 1`, `cap = 1812`. -/
theorem gapStep1_14 :
    bgGapDiagLoop (swBinOf 1) 1812 (mkBgMasks 1812) 2 21
      (bgUnpackL gapP1_13)
      (bgUnpackL gapQ1_13) [] =
      some ((bgUnpackL gapP1_14, bgUnpackL gapQ1_14), gapD1_14) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
