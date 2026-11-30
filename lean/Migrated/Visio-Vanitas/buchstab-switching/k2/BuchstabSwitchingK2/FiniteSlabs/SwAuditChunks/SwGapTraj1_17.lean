import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGapTrajData1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Gap DP bins `27..29` of `stepInv = 1`, `cap = 1812`. -/
theorem gapStep1_17 :
    bgGapDiagLoop (swBinOf 1) 1812 (mkBgMasks 1812) 3 27
      (bgUnpackL gapP1_16)
      (bgUnpackL gapQ1_16) [] =
      some ((bgUnpackL gapP1_17, bgUnpackL gapQ1_17), gapD1_17) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
