import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8Q_C_D1
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8Q_C_D2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8Q

theorem cstep_58 : runCountDp18.go (bins18For 8) (58 - 57) (57 + 1) c_57 = c_58 := by decide +kernel

theorem cstep_59 : runCountDp18.go (bins18For 8) (59 - 58) (58 + 1) c_58 = c_59 := by decide +kernel

theorem cstep_60 : runCountDp18.go (bins18For 8) (60 - 59) (59 + 1) c_59 = c_60 := by decide +kernel

theorem cstep_61 : runCountDp18.go (bins18For 8) (61 - 60) (60 + 1) c_60 = c_61 := by decide +kernel

theorem cstep_62 : runCountDp18.go (bins18For 8) (62 - 61) (61 + 1) c_61 = c_62 := by decide +kernel

theorem cstep_63 : runCountDp18.go (bins18For 8) (63 - 62) (62 + 1) c_62 = c_63 := by decide +kernel

theorem cstep_64 : runCountDp18.go (bins18For 8) (64 - 63) (63 + 1) c_63 = c_64 := by decide +kernel

end TrajT8Q
end BuchstabSwitchingK2.FiniteSlabs
