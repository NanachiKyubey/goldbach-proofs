import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_D20

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

theorem gstep_167 : runGapDp18.go (bins18For 2) 961 (167 - 165) (165 + 1) g_165 = g_167 := by decide +kernel

theorem gstep_168 : runGapDp18.go (bins18For 2) 961 (168 - 167) (167 + 1) g_167 = g_168 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs
