import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGapTrajData1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Gap DP bins `96..107` of `stepInv = 1`, `cap = 1812`. -/
theorem gapStep1_29 :
    bgGapDiagLoop (swBinOf 1) 1812 (mkBgMasks 1812) 12 96
      (bgUnpackL gapP1_28)
      (bgUnpackL gapQ1_28) [] =
      some ((bgUnpackL gapP1_29, bgUnpackL gapQ1_29), gapD1_29) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
