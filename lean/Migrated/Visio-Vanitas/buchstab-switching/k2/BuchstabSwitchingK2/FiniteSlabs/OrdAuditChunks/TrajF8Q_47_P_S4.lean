import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8Q_47_P_D0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajF8Q_47_P

theorem fstep_45 : runFoldedDp18.go (bins18For 8) true (45 - 44) (44 + 1) f_44.1 f_44.2 = f_45 := by decide +kernel

theorem fstep_46 : runFoldedDp18.go (bins18For 8) true (46 - 45) (45 + 1) f_45.1 f_45.2 = f_46 := by decide +kernel

end TrajF8Q_47_P
end BuchstabSwitchingK2.FiniteSlabs
