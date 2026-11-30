import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGapTrajData1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Gap DP bins `7..7` of `stepInv = 1`, `cap = 1812`. -/
theorem gapStep1_2 :
    bgGapDiagLoop (swBinOf 1) 1812 (mkBgMasks 1812) 1 7
      (bgUnpackL gapP1_1)
      (bgUnpackL gapQ1_1) [] =
      some ((bgUnpackL gapP1_2, bgUnpackL gapQ1_2), gapD1_2) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
