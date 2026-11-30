import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT16_G_D0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT16

theorem gstep_61 : runGapDp18.go (bins18For 16) 461 (61 - 0) (0 + 1) g_0 = g_61 := by decide +kernel

end TrajT16
end BuchstabSwitchingK2.FiniteSlabs
