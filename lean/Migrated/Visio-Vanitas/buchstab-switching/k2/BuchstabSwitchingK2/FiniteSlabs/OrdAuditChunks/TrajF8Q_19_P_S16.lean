import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8Q_19_P_D1
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8Q_19_P_D2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajF8Q_19_P

theorem fstep_78 : runFoldedDp18.go (bins18For 8) true (78 - 77) (77 + 1) f_77.1 f_77.2 = f_78 := by decide +kernel

theorem fstep_79 : runFoldedDp18.go (bins18For 8) true (79 - 78) (78 + 1) f_78.1 f_78.2 = f_79 := by decide +kernel

end TrajF8Q_19_P
end BuchstabSwitchingK2.FiniteSlabs
