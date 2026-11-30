import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGapTrajData1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Gap DP bins `77..85` of `stepInv = 1`, `cap = 1812`. -/
theorem gapStep1_27 :
    bgGapDiagLoop (swBinOf 1) 1812 (mkBgMasks 1812) 9 77
      (bgUnpackL gapP1_26)
      (bgUnpackL gapQ1_26) [] =
      some ((bgUnpackL gapP1_27, bgUnpackL gapQ1_27), gapD1_27) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
