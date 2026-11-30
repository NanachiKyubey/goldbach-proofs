import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8Q_C_D2
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8Q_C_D3

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8Q

theorem cstep_73 : runCountDp18.go (bins18For 8) (73 - 72) (72 + 1) c_72 = c_73 := by decide +kernel

theorem cstep_74 : runCountDp18.go (bins18For 8) (74 - 73) (73 + 1) c_73 = c_74 := by decide +kernel

theorem cstep_75 : runCountDp18.go (bins18For 8) (75 - 74) (74 + 1) c_74 = c_75 := by decide +kernel

theorem cstep_76 : runCountDp18.go (bins18For 8) (76 - 75) (75 + 1) c_75 = c_76 := by decide +kernel

theorem cstep_77 : runCountDp18.go (bins18For 8) (77 - 76) (76 + 1) c_76 = c_77 := by decide +kernel

theorem cstep_78 : runCountDp18.go (bins18For 8) (78 - 77) (77 + 1) c_77 = c_78 := by decide +kernel

theorem cstep_79 : runCountDp18.go (bins18For 8) (79 - 78) (78 + 1) c_78 = c_79 := by decide +kernel

end TrajT8Q
end BuchstabSwitchingK2.FiniteSlabs
