import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_G_D10

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

theorem gstep_151 : runGapDp18.go (bins18For 8) 982 (151 - 150) (150 + 1) g_150 = g_151 := by decide +kernel

theorem gstep_152 : runGapDp18.go (bins18For 8) 982 (152 - 151) (151 + 1) g_151 = g_152 := by decide +kernel

theorem gstep_153 : runGapDp18.go (bins18For 8) 982 (153 - 152) (152 + 1) g_152 = g_153 := by decide +kernel

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
