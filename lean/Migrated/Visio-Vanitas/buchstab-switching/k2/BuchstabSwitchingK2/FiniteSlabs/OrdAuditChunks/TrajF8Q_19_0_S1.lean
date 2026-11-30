import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8Q_19_0_D0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajF8Q_19_0

theorem fstep_36 : runFoldedDp18.go (bins18For 8) true (36 - 32) (32 + 1) f_32.1 f_32.2 = f_36 := by decide +kernel

end TrajF8Q_19_0
end BuchstabSwitchingK2.FiniteSlabs
