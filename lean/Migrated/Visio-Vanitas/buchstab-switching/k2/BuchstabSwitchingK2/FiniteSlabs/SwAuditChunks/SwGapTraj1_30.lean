import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGapTrajData1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Gap DP bins `108..120` of `stepInv = 1`, `cap = 1812`. -/
theorem gapStep1_30 :
    bgGapDiagLoop (swBinOf 1) 1812 (mkBgMasks 1812) 13 108
      (bgUnpackL gapP1_29)
      (bgUnpackL gapQ1_29) [] =
      some ((bgUnpackL gapP1_30, bgUnpackL gapQ1_30), gapD1_30) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
