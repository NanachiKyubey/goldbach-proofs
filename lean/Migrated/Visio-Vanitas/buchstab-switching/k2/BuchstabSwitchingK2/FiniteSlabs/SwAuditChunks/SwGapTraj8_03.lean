import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGapTrajData8

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Gap DP bins `121..232` of `stepInv = 8`, `cap = 797`. -/
theorem gapStep8_3 :
    bgGapDiagLoop (swBinOf 8) 797 (mkBgMasks 797) 112 121
      (bgUnpackL gapP8_2)
      (bgUnpackL gapQ8_2) [] =
      some ((bgUnpackL gapP8_3, bgUnpackL gapQ8_3), gapD8_3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
