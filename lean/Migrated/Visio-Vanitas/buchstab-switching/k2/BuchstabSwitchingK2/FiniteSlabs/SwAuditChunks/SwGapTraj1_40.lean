import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGapTrajData1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Gap DP bins `372..426` of `stepInv = 1`, `cap = 1812`. -/
theorem gapStep1_40 :
    bgGapDiagLoop (swBinOf 1) 1812 (mkBgMasks 1812) 55 372
      (bgUnpackL gapP1_39)
      (bgUnpackL gapQ1_39) [] =
      some ((bgUnpackL gapP1_40, bgUnpackL gapQ1_40), gapD1_40) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
