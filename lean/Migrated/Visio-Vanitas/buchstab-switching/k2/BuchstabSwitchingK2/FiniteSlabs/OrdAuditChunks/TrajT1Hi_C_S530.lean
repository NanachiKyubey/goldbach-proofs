import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D87
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D88

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_36_7 : addCountBin18.loopR c_35 36 (1 + cpref_36_6.length) cseg_36_7 cr_36_6 = c_36 := by decide +kernel
theorem cnonempty_36 : c_35.1.isEmpty = false := by decide
theorem crmax_36 : ((c_35.1.length - 1) / 36 == 0) = false := by decide
theorem ccoeffs_36 : binCountCoeffs18 (bins18For 1 36) ((c_35.1.length - 1) / 36) = cpref_36_7 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
