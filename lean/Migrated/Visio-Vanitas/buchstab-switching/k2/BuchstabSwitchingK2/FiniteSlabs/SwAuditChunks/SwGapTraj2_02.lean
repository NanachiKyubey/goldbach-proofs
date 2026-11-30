import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGapTrajData2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Gap DP bins `17..26` of `stepInv = 2`, `cap = 861`. -/
theorem gapStep2_2 :
    bgGapDiagLoop (swBinOf 2) 861 (mkBgMasks 861) 10 17
      (bgUnpackL gapP2_1)
      (bgUnpackL gapQ2_1) [] =
      some ((bgUnpackL gapP2_2, bgUnpackL gapQ2_2), gapD2_2) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
