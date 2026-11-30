import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGapTrajData8

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-- Gap DP bins `66..120` of `stepInv = 8`, `cap = 797`. -/
theorem gapStep8_2 :
    bgGapDiagLoop (swBinOf 8) 797 (mkBgMasks 797) 55 66
      (bgUnpackL gapP8_1)
      (bgUnpackL gapQ8_1) [] =
      some ((bgUnpackL gapP8_2, bgUnpackL gapQ8_2), gapD8_2) := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
