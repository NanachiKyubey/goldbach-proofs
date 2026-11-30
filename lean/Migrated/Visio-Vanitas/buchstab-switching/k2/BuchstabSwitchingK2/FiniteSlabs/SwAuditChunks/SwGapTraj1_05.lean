import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGapTrajData1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Gap DP bins `10..10` of `stepInv = 1`, `cap = 1812`. -/
theorem gapStep1_5 :
    bgGapDiagLoop (swBinOf 1) 1812 (mkBgMasks 1812) 1 10
      (bgUnpackL gapP1_4)
      (bgUnpackL gapQ1_4) [] =
      some ((bgUnpackL gapP1_5, bgUnpackL gapQ1_5), gapD1_5) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
