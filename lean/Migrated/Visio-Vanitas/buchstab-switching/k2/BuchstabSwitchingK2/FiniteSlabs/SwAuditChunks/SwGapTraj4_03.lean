import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGapTrajData4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Gap DP bins `107..211` of `stepInv = 4`, `cap = 634`. -/
theorem gapStep4_3 :
    bgGapDiagLoop (swBinOf 4) 634 (mkBgMasks 634) 105 107
      (bgUnpackL gapP4_2)
      (bgUnpackL gapQ4_2) [] =
      some ((bgUnpackL gapP4_3, bgUnpackL gapQ4_3), gapD4_3) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
