import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_G_D9

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

theorem gstep_136 : runGapDp18.go (bins18For 8) 982 (136 - 135) (135 + 1) g_135 = g_136 := by decide +kernel

theorem gstep_137 : runGapDp18.go (bins18For 8) 982 (137 - 136) (136 + 1) g_136 = g_137 := by decide +kernel

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
