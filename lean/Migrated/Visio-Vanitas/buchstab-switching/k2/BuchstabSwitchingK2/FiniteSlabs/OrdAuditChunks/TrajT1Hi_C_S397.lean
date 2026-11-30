import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D64
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D66

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_23_12 : addCountBin18.loopR c_22 23 (1 + cpref_23_11.length) cseg_23_12 cr_23_11 = c_23 := by decide +kernel
theorem cnonempty_23 : c_22.1.isEmpty = false := by decide
theorem crmax_23 : ((c_22.1.length - 1) / 23 == 0) = false := by decide
theorem ccoeffs_23 : binCountCoeffs18 (bins18For 1 23) ((c_22.1.length - 1) / 23) = cpref_23_12 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
