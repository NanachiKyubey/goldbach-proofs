import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8Q_G_D1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8Q

theorem gstep_60 : runGapDp18.go (bins18For 8) 457 (60 - 59) (59 + 1) g_59 = g_60 := by decide +kernel

theorem gstep_61 : runGapDp18.go (bins18For 8) 457 (61 - 60) (60 + 1) g_60 = g_61 := by decide +kernel

theorem gstep_62 : runGapDp18.go (bins18For 8) 457 (62 - 61) (61 + 1) g_61 = g_62 := by decide +kernel

theorem gstep_63 : runGapDp18.go (bins18For 8) 457 (63 - 62) (62 + 1) g_62 = g_63 := by decide +kernel

theorem gstep_64 : runGapDp18.go (bins18For 8) 457 (64 - 63) (63 + 1) g_63 = g_64 := by decide +kernel

end TrajT8Q
end BuchstabSwitchingK2.FiniteSlabs
