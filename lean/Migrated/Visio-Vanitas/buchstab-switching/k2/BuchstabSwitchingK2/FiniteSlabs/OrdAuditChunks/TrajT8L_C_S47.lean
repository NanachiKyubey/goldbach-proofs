import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_C_D3
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_C_D4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

theorem cstep_83 : runCountDp18.go (bins18For 8) (83 - 82) (82 + 1) c_82 = c_83 := by decide +kernel

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
