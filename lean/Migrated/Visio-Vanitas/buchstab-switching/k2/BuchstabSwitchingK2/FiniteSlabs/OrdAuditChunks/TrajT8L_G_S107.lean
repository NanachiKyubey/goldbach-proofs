import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_G_D8

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

theorem gstep_116 : runGapDp18.go (bins18For 8) 982 (116 - 115) (115 + 1) g_115 = g_116 := by decide +kernel

theorem gstep_117 : runGapDp18.go (bins18For 8) 982 (117 - 116) (116 + 1) g_116 = g_117 := by decide +kernel

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
