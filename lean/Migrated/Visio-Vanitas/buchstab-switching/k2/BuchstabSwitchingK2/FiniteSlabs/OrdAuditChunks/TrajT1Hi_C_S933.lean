import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D155

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_147_1 : addCountBin18.loopR c_146 147 (1 + cpref_147_0.length) cseg_147_1 cr_147_0 = c_147 := by decide +kernel
theorem cnonempty_147 : c_146.1.isEmpty = false := by decide
theorem crmax_147 : ((c_146.1.length - 1) / 147 == 0) = false := by decide
theorem ccoeffs_147 : binCountCoeffs18 (bins18For 1 147) ((c_146.1.length - 1) / 147) = cpref_147_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
