import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D137
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D138

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_101_2 : addCountBin18.loopR c_100 101 (1 + cpref_101_1.length) cseg_101_2 cr_101_1 = c_101 := by decide +kernel
theorem cnonempty_101 : c_100.1.isEmpty = false := by decide
theorem crmax_101 : ((c_100.1.length - 1) / 101 == 0) = false := by decide
theorem ccoeffs_101 : binCountCoeffs18 (bins18For 1 101) ((c_100.1.length - 1) / 101) = cpref_101_2 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
