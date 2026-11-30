import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8Q_47_P_D1
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8Q_47_P_D2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajF8Q_47_P

theorem fstep_59 : runFoldedDp18.go (bins18For 8) true (59 - 58) (58 + 1) f_58.1 f_58.2 = f_59 := by decide +kernel

theorem fstep_60 : runFoldedDp18.go (bins18For 8) true (60 - 59) (59 + 1) f_59.1 f_59.2 = f_60 := by decide +kernel

theorem fstep_61 : runFoldedDp18.go (bins18For 8) true (61 - 60) (60 + 1) f_60.1 f_60.2 = f_61 := by decide +kernel

end TrajF8Q_47_P
end BuchstabSwitchingK2.FiniteSlabs
