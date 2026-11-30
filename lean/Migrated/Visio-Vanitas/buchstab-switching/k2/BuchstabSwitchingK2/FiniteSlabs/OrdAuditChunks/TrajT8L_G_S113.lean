import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_G_D8
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_G_D9

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

theorem gstep_128 : runGapDp18.go (bins18For 8) 982 (128 - 127) (127 + 1) g_127 = g_128 := by decide +kernel

theorem gstep_129 : runGapDp18.go (bins18For 8) 982 (129 - 128) (128 + 1) g_128 = g_129 := by decide +kernel

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
