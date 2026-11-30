import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D148

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_126_1 : addCountBin18.loopR c_125 126 (1 + cpref_126_0.length) cseg_126_1 cr_126_0 = c_126 := by decide +kernel
theorem cnonempty_126 : c_125.1.isEmpty = false := by decide
theorem crmax_126 : ((c_125.1.length - 1) / 126 == 0) = false := by decide
theorem ccoeffs_126 : binCountCoeffs18 (bins18For 1 126) ((c_125.1.length - 1) / 126) = cpref_126_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
