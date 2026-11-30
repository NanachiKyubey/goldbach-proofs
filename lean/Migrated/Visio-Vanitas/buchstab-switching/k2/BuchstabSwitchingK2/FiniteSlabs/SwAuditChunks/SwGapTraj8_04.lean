import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGapTrajData8

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Gap DP bins `233..265` of `stepInv = 8`, `cap = 797`. -/
theorem gapStep8_4 :
    bgGapDiagLoop (swBinOf 8) 797 (mkBgMasks 797) 33 233
      (bgUnpackL gapP8_3)
      (bgUnpackL gapQ8_3) [] =
      some ((bgUnpackL gapP8_4, bgUnpackL gapQ8_4), gapD8_4) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
