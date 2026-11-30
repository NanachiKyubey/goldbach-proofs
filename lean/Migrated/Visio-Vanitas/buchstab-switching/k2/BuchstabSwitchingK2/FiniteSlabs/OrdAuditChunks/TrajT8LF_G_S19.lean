import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8LF_G_D1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8LF

theorem gstep_83 : runGapDp18.go (bins18For 8) 561 (83 - 82) (82 + 1) g_82 = g_83 := by decide +kernel

theorem gstep_84 : runGapDp18.go (bins18For 8) 561 (84 - 83) (83 + 1) g_83 = g_84 := by decide +kernel

theorem gstep_85 : runGapDp18.go (bins18For 8) 561 (85 - 84) (84 + 1) g_84 = g_85 := by decide +kernel

theorem gstep_86 : runGapDp18.go (bins18For 8) 561 (86 - 85) (85 + 1) g_85 = g_86 := by decide +kernel

theorem gstep_87 : runGapDp18.go (bins18For 8) 561 (87 - 86) (86 + 1) g_86 = g_87 := by decide +kernel

end TrajT8LF
end BuchstabSwitchingK2.FiniteSlabs
