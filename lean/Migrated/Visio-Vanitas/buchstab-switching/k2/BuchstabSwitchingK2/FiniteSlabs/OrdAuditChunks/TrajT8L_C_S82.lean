import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_C_D10

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

theorem cstep_160 : runCountDp18.go (bins18For 8) (160 - 159) (159 + 1) c_159 = c_160 := by decide +kernel

theorem cstep_161 : runCountDp18.go (bins18For 8) (161 - 160) (160 + 1) c_160 = c_161 := by decide +kernel

theorem cstep_162 : runCountDp18.go (bins18For 8) (162 - 161) (161 + 1) c_161 = c_162 := by decide +kernel

theorem cstep_163 : runCountDp18.go (bins18For 8) (163 - 162) (162 + 1) c_162 = c_163 := by decide +kernel

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
