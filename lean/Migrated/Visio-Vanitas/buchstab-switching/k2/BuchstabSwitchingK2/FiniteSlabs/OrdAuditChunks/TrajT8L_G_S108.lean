import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_G_D8

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

theorem gstep_118 : runGapDp18.go (bins18For 8) 982 (118 - 117) (117 + 1) g_117 = g_118 := by decide +kernel

theorem gstep_119 : runGapDp18.go (bins18For 8) 982 (119 - 118) (118 + 1) g_118 = g_119 := by decide +kernel

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
