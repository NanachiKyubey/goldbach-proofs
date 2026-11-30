import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8Q_G_D0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8Q_G_D1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8Q

theorem gstep_49 : runGapDp18.go (bins18For 8) 457 (49 - 48) (48 + 1) g_48 = g_49 := by decide +kernel

theorem gstep_50 : runGapDp18.go (bins18For 8) 457 (50 - 49) (49 + 1) g_49 = g_50 := by decide +kernel

theorem gstep_51 : runGapDp18.go (bins18For 8) 457 (51 - 50) (50 + 1) g_50 = g_51 := by decide +kernel

end TrajT8Q
end BuchstabSwitchingK2.FiniteSlabs
