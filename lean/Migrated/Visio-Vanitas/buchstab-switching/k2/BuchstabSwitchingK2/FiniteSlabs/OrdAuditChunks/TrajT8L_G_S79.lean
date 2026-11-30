import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_G_D6

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

theorem gstep_88 : runGapDp18.go (bins18For 8) 982 (88 - 87) (87 + 1) g_87 = g_88 := by decide +kernel

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
