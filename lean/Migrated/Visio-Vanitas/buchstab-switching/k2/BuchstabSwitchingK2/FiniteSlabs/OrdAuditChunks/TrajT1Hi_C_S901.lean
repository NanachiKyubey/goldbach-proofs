import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D150

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_131_1 : addCountBin18.loopR c_130 131 (1 + cpref_131_0.length) cseg_131_1 cr_131_0 = c_131 := by decide +kernel
theorem cnonempty_131 : c_130.1.isEmpty = false := by decide
theorem crmax_131 : ((c_130.1.length - 1) / 131 == 0) = false := by decide
theorem ccoeffs_131 : binCountCoeffs18 (bins18For 1 131) ((c_130.1.length - 1) / 131) = cpref_131_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
