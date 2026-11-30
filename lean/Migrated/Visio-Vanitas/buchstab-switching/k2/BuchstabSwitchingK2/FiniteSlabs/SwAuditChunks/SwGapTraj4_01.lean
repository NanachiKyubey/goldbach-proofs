import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGapTrajData4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Gap DP bins `1..41` of `stepInv = 4`, `cap = 634`. -/
theorem gapStep4_1 :
    bgGapDiagLoop (swBinOf 4) 634 (mkBgMasks 634) 41 1
      0
      0 [] =
      some ((bgUnpackL gapP4_1, bgUnpackL gapQ4_1), gapD4_1) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
