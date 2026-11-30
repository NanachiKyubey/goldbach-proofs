import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8LF_G_D0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8LF

theorem gstep_56 : runGapDp18.go (bins18For 8) 561 (56 - 54) (54 + 1) g_54 = g_56 := by decide +kernel

end TrajT8LF
end BuchstabSwitchingK2.FiniteSlabs
