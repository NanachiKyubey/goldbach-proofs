import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D143
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D144

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_113_2 : addCountBin18.loopR c_112 113 (1 + cpref_113_1.length) cseg_113_2 cr_113_1 = c_113 := by decide +kernel
theorem cnonempty_113 : c_112.1.isEmpty = false := by decide
theorem crmax_113 : ((c_112.1.length - 1) / 113 == 0) = false := by decide
theorem ccoeffs_113 : binCountCoeffs18 (bins18For 1 113) ((c_112.1.length - 1) / 113) = cpref_113_2 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
