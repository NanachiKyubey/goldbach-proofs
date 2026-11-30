import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_G_D8

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

theorem gstep_120 : runGapDp18.go (bins18For 8) 982 (120 - 119) (119 + 1) g_119 = g_120 := by decide +kernel

theorem gstep_121 : runGapDp18.go (bins18For 8) 982 (121 - 120) (120 + 1) g_120 = g_121 := by decide +kernel

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
