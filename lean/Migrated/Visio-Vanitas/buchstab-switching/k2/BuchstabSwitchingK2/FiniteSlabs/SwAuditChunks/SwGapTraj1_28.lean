import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGapTrajData1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Gap DP bins `86..95` of `stepInv = 1`, `cap = 1812`. -/
theorem gapStep1_28 :
    bgGapDiagLoop (swBinOf 1) 1812 (mkBgMasks 1812) 10 86
      (bgUnpackL gapP1_27)
      (bgUnpackL gapQ1_27) [] =
      some ((bgUnpackL gapP1_28, bgUnpackL gapQ1_28), gapD1_28) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
