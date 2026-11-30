import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_C_D16

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

theorem cstep_151 : runCountDp18.go (bins18For 2) (151 - 149) (149 + 1) c_149 = c_151 := by decide +kernel

theorem cstep_153 : runCountDp18.go (bins18For 2) (153 - 151) (151 + 1) c_151 = c_153 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs
