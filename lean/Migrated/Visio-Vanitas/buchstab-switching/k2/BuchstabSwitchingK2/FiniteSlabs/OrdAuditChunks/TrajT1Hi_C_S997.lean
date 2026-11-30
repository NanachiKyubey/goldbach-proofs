import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D166

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_179_1 : addCountBin18.loopR c_178 179 (1 + cpref_179_0.length) cseg_179_1 cr_179_0 = c_179 := by decide +kernel
theorem cnonempty_179 : c_178.1.isEmpty = false := by decide
theorem crmax_179 : ((c_178.1.length - 1) / 179 == 0) = false := by decide
theorem ccoeffs_179 : binCountCoeffs18 (bins18For 1 179) ((c_178.1.length - 1) / 179) = cpref_179_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
