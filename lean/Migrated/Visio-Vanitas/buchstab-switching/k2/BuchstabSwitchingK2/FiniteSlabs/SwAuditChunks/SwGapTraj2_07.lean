import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGapTrajData2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Gap DP bins `223..286` of `stepInv = 2`, `cap = 861`. -/
theorem gapStep2_7 :
    bgGapDiagLoop (swBinOf 2) 861 (mkBgMasks 861) 64 223
      (bgUnpackL gapP2_6)
      (bgUnpackL gapQ2_6) [] =
      some ((bgUnpackL gapP2_7, bgUnpackL gapQ2_7), gapD2_7) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
