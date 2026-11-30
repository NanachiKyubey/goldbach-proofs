import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGapTrajData1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Gap DP bins `30..32` of `stepInv = 1`, `cap = 1812`. -/
theorem gapStep1_18 :
    bgGapDiagLoop (swBinOf 1) 1812 (mkBgMasks 1812) 3 30
      (bgUnpackL gapP1_17)
      (bgUnpackL gapQ1_17) [] =
      some ((bgUnpackL gapP1_18, bgUnpackL gapQ1_18), gapD1_18) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
