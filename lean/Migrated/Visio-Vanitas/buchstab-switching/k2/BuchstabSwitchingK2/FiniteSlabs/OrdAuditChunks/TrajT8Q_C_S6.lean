import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8Q_C_D2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8Q

theorem cstep_65 : runCountDp18.go (bins18For 8) (65 - 64) (64 + 1) c_64 = c_65 := by decide +kernel

theorem cstep_66 : runCountDp18.go (bins18For 8) (66 - 65) (65 + 1) c_65 = c_66 := by decide +kernel

theorem cstep_67 : runCountDp18.go (bins18For 8) (67 - 66) (66 + 1) c_66 = c_67 := by decide +kernel

theorem cstep_68 : runCountDp18.go (bins18For 8) (68 - 67) (67 + 1) c_67 = c_68 := by decide +kernel

theorem cstep_69 : runCountDp18.go (bins18For 8) (69 - 68) (68 + 1) c_68 = c_69 := by decide +kernel

theorem cstep_70 : runCountDp18.go (bins18For 8) (70 - 69) (69 + 1) c_69 = c_70 := by decide +kernel

theorem cstep_71 : runCountDp18.go (bins18For 8) (71 - 70) (70 + 1) c_70 = c_71 := by decide +kernel

theorem cstep_72 : runCountDp18.go (bins18For 8) (72 - 71) (71 + 1) c_71 = c_72 := by decide +kernel

end TrajT8Q
end BuchstabSwitchingK2.FiniteSlabs
