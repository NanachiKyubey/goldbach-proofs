import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGapTrajData1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Gap DP bins `136..152` of `stepInv = 1`, `cap = 1812`. -/
theorem gapStep1_32 :
    bgGapDiagLoop (swBinOf 1) 1812 (mkBgMasks 1812) 17 136
      (bgUnpackL gapP1_31)
      (bgUnpackL gapQ1_31) [] =
      some ((bgUnpackL gapP1_32, bgUnpackL gapQ1_32), gapD1_32) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
