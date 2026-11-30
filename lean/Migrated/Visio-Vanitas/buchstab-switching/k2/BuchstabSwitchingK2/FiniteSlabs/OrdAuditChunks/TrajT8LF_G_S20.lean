import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8LF_G_D1
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8LF_G_D2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8LF

theorem gstep_88 : runGapDp18.go (bins18For 8) 561 (88 - 87) (87 + 1) g_87 = g_88 := by decide +kernel

theorem gstep_89 : runGapDp18.go (bins18For 8) 561 (89 - 88) (88 + 1) g_88 = g_89 := by decide +kernel

theorem gstep_90 : runGapDp18.go (bins18For 8) 561 (90 - 89) (89 + 1) g_89 = g_90 := by decide +kernel

theorem gstep_91 : runGapDp18.go (bins18For 8) 561 (91 - 90) (90 + 1) g_90 = g_91 := by decide +kernel

theorem gstep_92 : runGapDp18.go (bins18For 8) 561 (92 - 91) (91 + 1) g_91 = g_92 := by decide +kernel

end TrajT8LF
end BuchstabSwitchingK2.FiniteSlabs
