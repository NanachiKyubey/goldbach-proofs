import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8Q_19_0_D0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajF8Q_19_0

theorem fstep_50 : runFoldedDp18.go (bins18For 8) true (50 - 48) (48 + 1) f_48.1 f_48.2 = f_50 := by decide +kernel

end TrajF8Q_19_0
end BuchstabSwitchingK2.FiniteSlabs
