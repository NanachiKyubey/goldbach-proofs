import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8Q_G_D1
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8Q_G_D2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8Q

theorem gstep_65 : runGapDp18.go (bins18For 8) 457 (65 - 64) (64 + 1) g_64 = g_65 := by decide +kernel

theorem gstep_66 : runGapDp18.go (bins18For 8) 457 (66 - 65) (65 + 1) g_65 = g_66 := by decide +kernel

theorem gstep_67 : runGapDp18.go (bins18For 8) 457 (67 - 66) (66 + 1) g_66 = g_67 := by decide +kernel

theorem gstep_68 : runGapDp18.go (bins18For 8) 457 (68 - 67) (67 + 1) g_67 = g_68 := by decide +kernel

theorem gstep_69 : runGapDp18.go (bins18For 8) 457 (69 - 68) (68 + 1) g_68 = g_69 := by decide +kernel

theorem gstep_70 : runGapDp18.go (bins18For 8) 457 (70 - 69) (69 + 1) g_69 = g_70 := by decide +kernel

end TrajT8Q
end BuchstabSwitchingK2.FiniteSlabs
