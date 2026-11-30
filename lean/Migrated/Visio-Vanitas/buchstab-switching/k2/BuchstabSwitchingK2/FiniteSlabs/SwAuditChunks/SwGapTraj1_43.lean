import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGapTrajData1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Gap DP bins `569..603` of `stepInv = 1`, `cap = 1812`. -/
theorem gapStep1_43 :
    bgGapDiagLoop (swBinOf 1) 1812 (mkBgMasks 1812) 35 569
      (bgUnpackL gapP1_42)
      (bgUnpackL gapQ1_42) [] =
      some ((bgUnpackL gapP1_43, bgUnpackL gapQ1_43), gapD1_43) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
