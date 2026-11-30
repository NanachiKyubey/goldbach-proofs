import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGapTrajData1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Gap DP bins `121..135` of `stepInv = 1`, `cap = 1812`. -/
theorem gapStep1_31 :
    bgGapDiagLoop (swBinOf 1) 1812 (mkBgMasks 1812) 15 121
      (bgUnpackL gapP1_30)
      (bgUnpackL gapQ1_30) [] =
      some ((bgUnpackL gapP1_31, bgUnpackL gapQ1_31), gapD1_31) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
