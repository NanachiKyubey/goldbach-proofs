import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGapTrajData1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Gap DP bins `1..6` of `stepInv = 1`, `cap = 1812`. -/
theorem gapStep1_1 :
    bgGapDiagLoop (swBinOf 1) 1812 (mkBgMasks 1812) 6 1
      0
      0 [] =
      some ((bgUnpackL gapP1_1, bgUnpackL gapQ1_1), gapD1_1) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
