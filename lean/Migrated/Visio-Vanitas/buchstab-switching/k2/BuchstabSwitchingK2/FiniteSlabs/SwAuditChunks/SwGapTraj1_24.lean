import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGapTrajData1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Gap DP bins `56..61` of `stepInv = 1`, `cap = 1812`. -/
theorem gapStep1_24 :
    bgGapDiagLoop (swBinOf 1) 1812 (mkBgMasks 1812) 6 56
      (bgUnpackL gapP1_23)
      (bgUnpackL gapQ1_23) [] =
      some ((bgUnpackL gapP1_24, bgUnpackL gapQ1_24), gapD1_24) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
