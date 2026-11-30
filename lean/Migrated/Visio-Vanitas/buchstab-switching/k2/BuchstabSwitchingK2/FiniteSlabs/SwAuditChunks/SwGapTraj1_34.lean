import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGapTrajData1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Gap DP bins `173..195` of `stepInv = 1`, `cap = 1812`. -/
theorem gapStep1_34 :
    bgGapDiagLoop (swBinOf 1) 1812 (mkBgMasks 1812) 23 173
      (bgUnpackL gapP1_33)
      (bgUnpackL gapQ1_33) [] =
      some ((bgUnpackL gapP1_34, bgUnpackL gapQ1_34), gapD1_34) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
