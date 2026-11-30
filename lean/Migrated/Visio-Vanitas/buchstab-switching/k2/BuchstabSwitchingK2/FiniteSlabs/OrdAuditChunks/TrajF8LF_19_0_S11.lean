import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8LF_19_0_D1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajF8LF_19_0

theorem fstep_76 : runFoldedDp18.go (bins18For 8) false (76 - 71) (71 + 1) f_71.1 f_71.2 = f_76 := by decide +kernel

end TrajF8LF_19_0
end BuchstabSwitchingK2.FiniteSlabs
