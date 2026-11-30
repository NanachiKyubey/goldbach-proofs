import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT16_C_D0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT16

theorem cstep_65 : runCountDp18.go (bins18For 16) (65 - 0) (0 + 1) c_0 = c_65 := by decide +kernel

theorem cstep_66 : runCountDp18.go (bins18For 16) (66 - 65) (65 + 1) c_65 = c_66 := by decide +kernel

theorem cstep_67 : runCountDp18.go (bins18For 16) (67 - 66) (66 + 1) c_66 = c_67 := by decide +kernel

theorem cstep_68 : runCountDp18.go (bins18For 16) (68 - 67) (67 + 1) c_67 = c_68 := by decide +kernel

theorem cstep_69 : runCountDp18.go (bins18For 16) (69 - 68) (68 + 1) c_68 = c_69 := by decide +kernel

end TrajT16
end BuchstabSwitchingK2.FiniteSlabs
