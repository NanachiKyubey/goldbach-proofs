import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8Q_47_P_D0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajF8Q_47_P

theorem fstep_43 : runFoldedDp18.go (bins18For 8) true (43 - 42) (42 + 1) f_42.1 f_42.2 = f_43 := by decide +kernel

theorem fstep_44 : runFoldedDp18.go (bins18For 8) true (44 - 43) (43 + 1) f_43.1 f_43.2 = f_44 := by decide +kernel

end TrajF8Q_47_P
end BuchstabSwitchingK2.FiniteSlabs
