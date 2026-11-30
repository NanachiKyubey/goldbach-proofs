import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8Q_19_0_D1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajF8Q_19_0

theorem fstep_68 : runFoldedDp18.go (bins18For 8) true (68 - 64) (64 + 1) f_64.1 f_64.2 = f_68 := by decide +kernel

end TrajF8Q_19_0
end BuchstabSwitchingK2.FiniteSlabs
