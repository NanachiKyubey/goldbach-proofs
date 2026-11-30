import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_C_D16

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

theorem cstep_167 : runCountDp18.go (bins18For 2) (167 - 165) (165 + 1) c_165 = c_167 := by decide +kernel

theorem cstep_168 : runCountDp18.go (bins18For 2) (168 - 167) (167 + 1) c_167 = c_168 := by decide +kernel

theorem cstep_170 : runCountDp18.go (bins18For 2) (170 - 168) (168 + 1) c_168 = c_170 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs
