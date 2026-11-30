import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D143

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_112_2 : addCountBin18.loopR c_111 112 (1 + cpref_112_1.length) cseg_112_2 cr_112_1 = c_112 := by decide +kernel
theorem cnonempty_112 : c_111.1.isEmpty = false := by decide
theorem crmax_112 : ((c_111.1.length - 1) / 112 == 0) = false := by decide
theorem ccoeffs_112 : binCountCoeffs18 (bins18For 1 112) ((c_111.1.length - 1) / 112) = cpref_112_2 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
