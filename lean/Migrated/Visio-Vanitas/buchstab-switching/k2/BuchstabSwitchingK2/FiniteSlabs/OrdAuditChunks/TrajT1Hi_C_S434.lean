import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D70
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D72

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_26_11 : addCountBin18.loopR c_25 26 (1 + cpref_26_10.length) cseg_26_11 cr_26_10 = c_26 := by decide +kernel
theorem cnonempty_26 : c_25.1.isEmpty = false := by decide
theorem crmax_26 : ((c_25.1.length - 1) / 26 == 0) = false := by decide
theorem ccoeffs_26 : binCountCoeffs18 (bins18For 1 26) ((c_25.1.length - 1) / 26) = cpref_26_11 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
