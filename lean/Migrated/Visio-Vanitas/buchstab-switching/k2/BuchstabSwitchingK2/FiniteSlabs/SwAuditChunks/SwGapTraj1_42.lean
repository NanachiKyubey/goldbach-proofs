import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGapTrajData1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Gap DP bins `493..568` of `stepInv = 1`, `cap = 1812`. -/
theorem gapStep1_42 :
    bgGapDiagLoop (swBinOf 1) 1812 (mkBgMasks 1812) 76 493
      (bgUnpackL gapP1_41)
      (bgUnpackL gapQ1_41) [] =
      some ((bgUnpackL gapP1_42, bgUnpackL gapQ1_42), gapD1_42) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
