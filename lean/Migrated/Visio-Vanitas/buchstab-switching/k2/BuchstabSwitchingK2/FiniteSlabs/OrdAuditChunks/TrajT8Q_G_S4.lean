import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8Q_G_D0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8Q

theorem gstep_46 : runGapDp18.go (bins18For 8) 457 (46 - 45) (45 + 1) g_45 = g_46 := by decide +kernel

theorem gstep_47 : runGapDp18.go (bins18For 8) 457 (47 - 46) (46 + 1) g_46 = g_47 := by decide +kernel

theorem gstep_48 : runGapDp18.go (bins18For 8) 457 (48 - 47) (47 + 1) g_47 = g_48 := by decide +kernel

end TrajT8Q
end BuchstabSwitchingK2.FiniteSlabs
