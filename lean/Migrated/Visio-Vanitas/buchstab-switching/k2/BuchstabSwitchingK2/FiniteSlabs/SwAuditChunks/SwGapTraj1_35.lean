import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGapTrajData1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Gap DP bins `196..221` of `stepInv = 1`, `cap = 1812`. -/
theorem gapStep1_35 :
    bgGapDiagLoop (swBinOf 1) 1812 (mkBgMasks 1812) 26 196
      (bgUnpackL gapP1_34)
      (bgUnpackL gapQ1_34) [] =
      some ((bgUnpackL gapP1_35, bgUnpackL gapQ1_35), gapD1_35) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
