import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGapTrajData1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Gap DP bins `41..44` of `stepInv = 1`, `cap = 1812`. -/
theorem gapStep1_21 :
    bgGapDiagLoop (swBinOf 1) 1812 (mkBgMasks 1812) 4 41
      (bgUnpackL gapP1_20)
      (bgUnpackL gapQ1_20) [] =
      some ((bgUnpackL gapP1_21, bgUnpackL gapQ1_21), gapD1_21) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
