import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGapTrajData16

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Gap DP bins `1..96` of `stepInv = 16`, `cap = 290`. -/
theorem gapStep16_1 :
    bgGapDiagLoop (swBinOf 16) 290 (mkBgMasks 290) 96 1
      0
      0 [] =
      some ((bgUnpackL gapP16_1, bgUnpackL gapQ16_1), gapD16_1) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
