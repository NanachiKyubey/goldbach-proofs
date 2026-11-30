import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGapTrajData1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Gap DP bins `45..49` of `stepInv = 1`, `cap = 1812`. -/
theorem gapStep1_22 :
    bgGapDiagLoop (swBinOf 1) 1812 (mkBgMasks 1812) 5 45
      (bgUnpackL gapP1_21)
      (bgUnpackL gapQ1_21) [] =
      some ((bgUnpackL gapP1_22, bgUnpackL gapQ1_22), gapD1_22) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
