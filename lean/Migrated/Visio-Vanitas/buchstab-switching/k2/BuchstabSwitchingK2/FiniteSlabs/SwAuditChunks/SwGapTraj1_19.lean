import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGapTrajData1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Gap DP bins `33..36` of `stepInv = 1`, `cap = 1812`. -/
theorem gapStep1_19 :
    bgGapDiagLoop (swBinOf 1) 1812 (mkBgMasks 1812) 4 33
      (bgUnpackL gapP1_18)
      (bgUnpackL gapQ1_18) [] =
      some ((bgUnpackL gapP1_19, bgUnpackL gapQ1_19), gapD1_19) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
