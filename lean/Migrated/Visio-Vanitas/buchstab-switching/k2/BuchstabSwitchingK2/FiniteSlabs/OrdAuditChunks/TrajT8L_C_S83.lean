import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_C_D10

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

theorem cstep_164 : runCountDp18.go (bins18For 8) (164 - 163) (163 + 1) c_163 = c_164 := by decide +kernel

theorem cstep_165 : runCountDp18.go (bins18For 8) (165 - 164) (164 + 1) c_164 = c_165 := by decide +kernel

theorem cstep_166 : runCountDp18.go (bins18For 8) (166 - 165) (165 + 1) c_165 = c_166 := by decide +kernel

theorem cstep_167 : runCountDp18.go (bins18For 8) (167 - 166) (166 + 1) c_166 = c_167 := by decide +kernel

theorem cstep_168 : runCountDp18.go (bins18For 8) (168 - 167) (167 + 1) c_167 = c_168 := by decide +kernel

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
