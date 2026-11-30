import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGapTrajData1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Gap DP bins `287..326` of `stepInv = 1`, `cap = 1812`. -/
theorem gapStep1_38 :
    bgGapDiagLoop (swBinOf 1) 1812 (mkBgMasks 1812) 40 287
      (bgUnpackL gapP1_37)
      (bgUnpackL gapQ1_37) [] =
      some ((bgUnpackL gapP1_38, bgUnpackL gapQ1_38), gapD1_38) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
