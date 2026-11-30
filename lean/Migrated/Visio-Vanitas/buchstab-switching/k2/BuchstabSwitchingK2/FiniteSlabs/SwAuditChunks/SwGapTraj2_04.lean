import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGapTrajData2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Gap DP bins `45..74` of `stepInv = 2`, `cap = 861`. -/
theorem gapStep2_4 :
    bgGapDiagLoop (swBinOf 2) 861 (mkBgMasks 861) 30 45
      (bgUnpackL gapP2_3)
      (bgUnpackL gapQ2_3) [] =
      some ((bgUnpackL gapP2_4, bgUnpackL gapQ2_4), gapD2_4) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
