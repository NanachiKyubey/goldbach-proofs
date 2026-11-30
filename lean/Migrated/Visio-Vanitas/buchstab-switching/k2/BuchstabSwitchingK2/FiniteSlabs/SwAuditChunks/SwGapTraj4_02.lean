import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGapTrajData4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Gap DP bins `42..106` of `stepInv = 4`, `cap = 634`. -/
theorem gapStep4_2 :
    bgGapDiagLoop (swBinOf 4) 634 (mkBgMasks 634) 65 42
      (bgUnpackL gapP4_1)
      (bgUnpackL gapQ4_1) [] =
      some ((bgUnpackL gapP4_2, bgUnpackL gapQ4_2), gapD4_2) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
