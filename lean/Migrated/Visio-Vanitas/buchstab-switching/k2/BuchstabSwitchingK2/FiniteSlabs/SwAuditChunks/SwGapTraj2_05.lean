import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGapTrajData2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Gap DP bins `75..127` of `stepInv = 2`, `cap = 861`. -/
theorem gapStep2_5 :
    bgGapDiagLoop (swBinOf 2) 861 (mkBgMasks 861) 53 75
      (bgUnpackL gapP2_4)
      (bgUnpackL gapQ2_4) [] =
      some ((bgUnpackL gapP2_5, bgUnpackL gapQ2_5), gapD2_5) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
