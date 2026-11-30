import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D153
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D154

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_142_1 : addCountBin18.loopR c_141 142 (1 + cpref_142_0.length) cseg_142_1 cr_142_0 = c_142 := by decide +kernel
theorem cnonempty_142 : c_141.1.isEmpty = false := by decide
theorem crmax_142 : ((c_141.1.length - 1) / 142 == 0) = false := by decide
theorem ccoeffs_142 : binCountCoeffs18 (bins18For 1 142) ((c_141.1.length - 1) / 142) = cpref_142_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
