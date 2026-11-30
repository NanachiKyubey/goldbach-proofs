import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGapTrajData1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Gap DP bins `37..40` of `stepInv = 1`, `cap = 1812`. -/
theorem gapStep1_20 :
    bgGapDiagLoop (swBinOf 1) 1812 (mkBgMasks 1812) 4 37
      (bgUnpackL gapP1_19)
      (bgUnpackL gapQ1_19) [] =
      some ((bgUnpackL gapP1_20, bgUnpackL gapQ1_20), gapD1_20) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
