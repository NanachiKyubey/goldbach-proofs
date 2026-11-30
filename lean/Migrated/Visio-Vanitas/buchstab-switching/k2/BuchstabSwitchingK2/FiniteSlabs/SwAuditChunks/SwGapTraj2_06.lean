import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGapTrajData2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Gap DP bins `128..222` of `stepInv = 2`, `cap = 861`. -/
theorem gapStep2_6 :
    bgGapDiagLoop (swBinOf 2) 861 (mkBgMasks 861) 95 128
      (bgUnpackL gapP2_5)
      (bgUnpackL gapQ2_5) [] =
      some ((bgUnpackL gapP2_6, bgUnpackL gapQ2_6), gapD2_6) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
