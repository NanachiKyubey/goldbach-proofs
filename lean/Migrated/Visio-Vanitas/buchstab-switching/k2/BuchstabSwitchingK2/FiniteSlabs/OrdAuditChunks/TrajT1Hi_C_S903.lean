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

theorem crstep_132_1 : addCountBin18.loopR c_131 132 (1 + cpref_132_0.length) cseg_132_1 cr_132_0 = c_132 := by decide +kernel
theorem cnonempty_132 : c_131.1.isEmpty = false := by decide
theorem crmax_132 : ((c_131.1.length - 1) / 132 == 0) = false := by decide
theorem ccoeffs_132 : binCountCoeffs18 (bins18For 1 132) ((c_131.1.length - 1) / 132) = cpref_132_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
