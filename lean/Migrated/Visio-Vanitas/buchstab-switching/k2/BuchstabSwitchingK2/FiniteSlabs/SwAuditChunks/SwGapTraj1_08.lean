import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGapTrajData1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Gap DP bins `13..13` of `stepInv = 1`, `cap = 1812`. -/
theorem gapStep1_8 :
    bgGapDiagLoop (swBinOf 1) 1812 (mkBgMasks 1812) 1 13
      (bgUnpackL gapP1_7)
      (bgUnpackL gapQ1_7) [] =
      some ((bgUnpackL gapP1_8, bgUnpackL gapQ1_8), gapD1_8) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
