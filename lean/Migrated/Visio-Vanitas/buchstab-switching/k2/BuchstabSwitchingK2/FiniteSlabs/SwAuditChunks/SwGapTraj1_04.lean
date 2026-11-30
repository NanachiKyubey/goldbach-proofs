import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGapTrajData1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Gap DP bins `9..9` of `stepInv = 1`, `cap = 1812`. -/
theorem gapStep1_4 :
    bgGapDiagLoop (swBinOf 1) 1812 (mkBgMasks 1812) 1 9
      (bgUnpackL gapP1_3)
      (bgUnpackL gapQ1_3) [] =
      some ((bgUnpackL gapP1_4, bgUnpackL gapQ1_4), gapD1_4) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
