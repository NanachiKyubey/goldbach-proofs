import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8Q_G_D1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8Q

theorem gstep_52 : runGapDp18.go (bins18For 8) 457 (52 - 51) (51 + 1) g_51 = g_52 := by decide +kernel

theorem gstep_53 : runGapDp18.go (bins18For 8) 457 (53 - 52) (52 + 1) g_52 = g_53 := by decide +kernel

theorem gstep_54 : runGapDp18.go (bins18For 8) 457 (54 - 53) (53 + 1) g_53 = g_54 := by decide +kernel

theorem gstep_55 : runGapDp18.go (bins18For 8) 457 (55 - 54) (54 + 1) g_54 = g_55 := by decide +kernel

end TrajT8Q
end BuchstabSwitchingK2.FiniteSlabs
