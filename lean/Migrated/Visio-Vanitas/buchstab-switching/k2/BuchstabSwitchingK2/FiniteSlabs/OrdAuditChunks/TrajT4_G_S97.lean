import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_G_D8

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

theorem gstep_113 : runGapDp18.go (bins18For 4) 745 (113 - 112) (112 + 1) g_112 = g_113 := by decide +kernel

theorem gstep_114 : runGapDp18.go (bins18For 4) 745 (114 - 113) (113 + 1) g_113 = g_114 := by decide +kernel

theorem gstep_115 : runGapDp18.go (bins18For 4) 745 (115 - 114) (114 + 1) g_114 = g_115 := by decide +kernel

theorem gstep_116 : runGapDp18.go (bins18For 4) 745 (116 - 115) (115 + 1) g_115 = g_116 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs
