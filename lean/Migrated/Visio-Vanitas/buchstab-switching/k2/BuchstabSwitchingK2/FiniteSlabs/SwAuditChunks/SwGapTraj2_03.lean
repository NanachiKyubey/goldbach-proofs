import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGapTrajData2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Gap DP bins `27..44` of `stepInv = 2`, `cap = 861`. -/
theorem gapStep2_3 :
    bgGapDiagLoop (swBinOf 2) 861 (mkBgMasks 861) 18 27
      (bgUnpackL gapP2_2)
      (bgUnpackL gapQ2_2) [] =
      some ((bgUnpackL gapP2_3, bgUnpackL gapQ2_3), gapD2_3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
