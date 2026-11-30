import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8Q_47_0_D0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajF8Q_47_0

theorem fstep_41 : runFoldedDp18.go (bins18For 8) true (41 - 40) (40 + 1) f_40.1 f_40.2 = f_41 := by decide +kernel

theorem fstep_42 : runFoldedDp18.go (bins18For 8) true (42 - 41) (41 + 1) f_41.1 f_41.2 = f_42 := by decide +kernel

end TrajF8Q_47_0
end BuchstabSwitchingK2.FiniteSlabs
