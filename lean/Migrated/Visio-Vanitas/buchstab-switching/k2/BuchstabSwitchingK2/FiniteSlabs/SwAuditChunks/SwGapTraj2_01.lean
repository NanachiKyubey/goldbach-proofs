import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGapTrajData2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Gap DP bins `1..16` of `stepInv = 2`, `cap = 861`. -/
theorem gapStep2_1 :
    bgGapDiagLoop (swBinOf 2) 861 (mkBgMasks 861) 16 1
      0
      0 [] =
      some ((bgUnpackL gapP2_1, bgUnpackL gapQ2_1), gapD2_1) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
