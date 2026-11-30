import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_C_D16

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

theorem cstep_163 : runCountDp18.go (bins18For 2) (163 - 161) (161 + 1) c_161 = c_163 := by decide +kernel

theorem cstep_165 : runCountDp18.go (bins18For 2) (165 - 163) (163 + 1) c_163 = c_165 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs
