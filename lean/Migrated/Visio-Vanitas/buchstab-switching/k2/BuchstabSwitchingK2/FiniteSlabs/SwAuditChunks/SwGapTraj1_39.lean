import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGapTrajData1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Gap DP bins `327..371` of `stepInv = 1`, `cap = 1812`. -/
theorem gapStep1_39 :
    bgGapDiagLoop (swBinOf 1) 1812 (mkBgMasks 1812) 45 327
      (bgUnpackL gapP1_38)
      (bgUnpackL gapQ1_38) [] =
      some ((bgUnpackL gapP1_39, bgUnpackL gapQ1_39), gapD1_39) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
