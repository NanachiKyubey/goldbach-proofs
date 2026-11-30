import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_D19

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

theorem gstep_144 : runGapDp18.go (bins18For 2) 961 (144 - 142) (142 + 1) g_142 = g_144 := by decide +kernel

theorem gstep_145 : runGapDp18.go (bins18For 2) 961 (145 - 144) (144 + 1) g_144 = g_145 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs
