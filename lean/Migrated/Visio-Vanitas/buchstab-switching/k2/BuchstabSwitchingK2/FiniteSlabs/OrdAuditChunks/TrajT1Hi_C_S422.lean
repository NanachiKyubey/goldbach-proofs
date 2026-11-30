import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D68
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D70

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_25_11 : addCountBin18.loopR c_24 25 (1 + cpref_25_10.length) cseg_25_11 cr_25_10 = c_25 := by decide +kernel
theorem cnonempty_25 : c_24.1.isEmpty = false := by decide
theorem crmax_25 : ((c_24.1.length - 1) / 25 == 0) = false := by decide
theorem ccoeffs_25 : binCountCoeffs18 (bins18For 1 25) ((c_24.1.length - 1) / 25) = cpref_25_11 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
