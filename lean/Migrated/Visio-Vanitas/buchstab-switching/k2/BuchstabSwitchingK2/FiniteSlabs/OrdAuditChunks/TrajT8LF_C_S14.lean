import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8LF_C_D1
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8LF_C_D2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8LF

theorem cstep_89 : runCountDp18.go (bins18For 8) (89 - 88) (88 + 1) c_88 = c_89 := by decide +kernel

theorem cstep_90 : runCountDp18.go (bins18For 8) (90 - 89) (89 + 1) c_89 = c_90 := by decide +kernel

theorem cstep_91 : runCountDp18.go (bins18For 8) (91 - 90) (90 + 1) c_90 = c_91 := by decide +kernel

theorem cstep_92 : runCountDp18.go (bins18For 8) (92 - 91) (91 + 1) c_91 = c_92 := by decide +kernel

theorem cstep_93 : runCountDp18.go (bins18For 8) (93 - 92) (92 + 1) c_92 = c_93 := by decide +kernel

theorem cstep_94 : runCountDp18.go (bins18For 8) (94 - 93) (93 + 1) c_93 = c_94 := by decide +kernel

theorem cstep_95 : runCountDp18.go (bins18For 8) (95 - 94) (94 + 1) c_94 = c_95 := by decide +kernel

theorem cstep_96 : runCountDp18.go (bins18For 8) (96 - 95) (95 + 1) c_95 = c_96 := by decide +kernel

end TrajT8LF
end BuchstabSwitchingK2.FiniteSlabs
