import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGapTrajData1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Gap DP bins `252..286` of `stepInv = 1`, `cap = 1812`. -/
theorem gapStep1_37 :
    bgGapDiagLoop (swBinOf 1) 1812 (mkBgMasks 1812) 35 252
      (bgUnpackL gapP1_36)
      (bgUnpackL gapQ1_36) [] =
      some ((bgUnpackL gapP1_37, bgUnpackL gapQ1_37), gapD1_37) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
