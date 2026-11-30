import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8Q_G_D0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8Q

theorem gstep_43 : runGapDp18.go (bins18For 8) 457 (43 - 42) (42 + 1) g_42 = g_43 := by decide +kernel

theorem gstep_44 : runGapDp18.go (bins18For 8) 457 (44 - 43) (43 + 1) g_43 = g_44 := by decide +kernel

theorem gstep_45 : runGapDp18.go (bins18For 8) 457 (45 - 44) (44 + 1) g_44 = g_45 := by decide +kernel

end TrajT8Q
end BuchstabSwitchingK2.FiniteSlabs
