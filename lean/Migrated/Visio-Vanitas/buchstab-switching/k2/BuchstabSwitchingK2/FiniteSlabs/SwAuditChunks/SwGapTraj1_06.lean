import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGapTrajData1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Gap DP bins `11..11` of `stepInv = 1`, `cap = 1812`. -/
theorem gapStep1_6 :
    bgGapDiagLoop (swBinOf 1) 1812 (mkBgMasks 1812) 1 11
      (bgUnpackL gapP1_5)
      (bgUnpackL gapQ1_5) [] =
      some ((bgUnpackL gapP1_6, bgUnpackL gapQ1_6), gapD1_6) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
