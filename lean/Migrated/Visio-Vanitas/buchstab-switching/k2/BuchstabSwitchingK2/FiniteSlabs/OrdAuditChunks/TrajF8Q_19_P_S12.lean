import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8Q_19_P_D1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajF8Q_19_P

theorem fstep_64 : runFoldedDp18.go (bins18For 8) true (64 - 61) (61 + 1) f_61.1 f_61.2 = f_64 := by decide +kernel

end TrajF8Q_19_P
end BuchstabSwitchingK2.FiniteSlabs
