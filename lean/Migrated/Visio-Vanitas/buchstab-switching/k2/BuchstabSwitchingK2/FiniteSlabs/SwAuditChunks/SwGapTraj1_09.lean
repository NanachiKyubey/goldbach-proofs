import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGapTrajData1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Gap DP bins `14..14` of `stepInv = 1`, `cap = 1812`. -/
theorem gapStep1_9 :
    bgGapDiagLoop (swBinOf 1) 1812 (mkBgMasks 1812) 1 14
      (bgUnpackL gapP1_8)
      (bgUnpackL gapQ1_8) [] =
      some ((bgUnpackL gapP1_9, bgUnpackL gapQ1_9), gapD1_9) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
