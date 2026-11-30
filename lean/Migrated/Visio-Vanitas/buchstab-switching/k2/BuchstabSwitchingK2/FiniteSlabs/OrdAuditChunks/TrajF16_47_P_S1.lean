import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF16_47_P_D0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF16_47_P_D1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajF16_47_P

theorem fstep_73 : runFoldedDp18.go (bins18For 16) true (73 - 72) (72 + 1) f_72.1 f_72.2 = f_73 := by decide +kernel

theorem fstep_74 : runFoldedDp18.go (bins18For 16) true (74 - 73) (73 + 1) f_73.1 f_73.2 = f_74 := by decide +kernel

theorem fstep_75 : runFoldedDp18.go (bins18For 16) true (75 - 74) (74 + 1) f_74.1 f_74.2 = f_75 := by decide +kernel

theorem fstep_76 : runFoldedDp18.go (bins18For 16) true (76 - 75) (75 + 1) f_75.1 f_75.2 = f_76 := by decide +kernel

end TrajF16_47_P
end BuchstabSwitchingK2.FiniteSlabs
