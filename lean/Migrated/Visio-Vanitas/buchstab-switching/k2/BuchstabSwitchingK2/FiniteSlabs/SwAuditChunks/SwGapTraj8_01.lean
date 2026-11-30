import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGapTrajData8

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Gap DP bins `1..65` of `stepInv = 8`, `cap = 797`. -/
theorem gapStep8_1 :
    bgGapDiagLoop (swBinOf 8) 797 (mkBgMasks 797) 65 1
      0
      0 [] =
      some ((bgUnpackL gapP8_1, bgUnpackL gapQ8_1), gapD8_1) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
