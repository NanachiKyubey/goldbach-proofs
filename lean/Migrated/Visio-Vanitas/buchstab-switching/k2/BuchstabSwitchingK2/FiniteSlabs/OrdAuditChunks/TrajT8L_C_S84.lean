import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_C_D10
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_C_D11

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

theorem cstep_169 : runCountDp18.go (bins18For 8) (169 - 168) (168 + 1) c_168 = c_169 := by decide +kernel

theorem cstep_170 : runCountDp18.go (bins18For 8) (170 - 169) (169 + 1) c_169 = c_170 := by decide +kernel

theorem cstep_171 : runCountDp18.go (bins18For 8) (171 - 170) (170 + 1) c_170 = c_171 := by decide +kernel

theorem cstep_172 : runCountDp18.go (bins18For 8) (172 - 171) (171 + 1) c_171 = c_172 := by decide +kernel

theorem cstep_173 : runCountDp18.go (bins18For 8) (173 - 172) (172 + 1) c_172 = c_173 := by decide +kernel

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
