import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D138

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_102_2 : addCountBin18.loopR c_101 102 (1 + cpref_102_1.length) cseg_102_2 cr_102_1 = c_102 := by decide +kernel
theorem cnonempty_102 : c_101.1.isEmpty = false := by decide
theorem crmax_102 : ((c_101.1.length - 1) / 102 == 0) = false := by decide
theorem ccoeffs_102 : binCountCoeffs18 (bins18For 1 102) ((c_101.1.length - 1) / 102) = cpref_102_2 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
