import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGapTrajData1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Gap DP bins `19..20` of `stepInv = 1`, `cap = 1812`. -/
theorem gapStep1_13 :
    bgGapDiagLoop (swBinOf 1) 1812 (mkBgMasks 1812) 2 19
      (bgUnpackL gapP1_12)
      (bgUnpackL gapQ1_12) [] =
      some ((bgUnpackL gapP1_13, bgUnpackL gapQ1_13), gapD1_13) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
