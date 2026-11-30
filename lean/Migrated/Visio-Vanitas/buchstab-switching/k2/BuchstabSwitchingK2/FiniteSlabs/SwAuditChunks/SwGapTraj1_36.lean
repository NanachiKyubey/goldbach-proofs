import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGapTrajData1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Gap DP bins `222..251` of `stepInv = 1`, `cap = 1812`. -/
theorem gapStep1_36 :
    bgGapDiagLoop (swBinOf 1) 1812 (mkBgMasks 1812) 30 222
      (bgUnpackL gapP1_35)
      (bgUnpackL gapQ1_35) [] =
      some ((bgUnpackL gapP1_36, bgUnpackL gapQ1_36), gapD1_36) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
