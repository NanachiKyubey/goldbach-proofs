import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8Q_G_D2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8Q

theorem gstep_78 : runGapDp18.go (bins18For 8) 457 (78 - 77) (77 + 1) g_77 = g_78 := by decide +kernel

theorem gstep_79 : runGapDp18.go (bins18For 8) 457 (79 - 78) (78 + 1) g_78 = g_79 := by decide +kernel

end TrajT8Q
end BuchstabSwitchingK2.FiniteSlabs
