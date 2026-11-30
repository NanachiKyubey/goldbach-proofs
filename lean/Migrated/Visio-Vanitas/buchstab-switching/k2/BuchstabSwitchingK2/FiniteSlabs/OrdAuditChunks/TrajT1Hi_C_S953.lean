import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D158
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D159

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_157_1 : addCountBin18.loopR c_156 157 (1 + cpref_157_0.length) cseg_157_1 cr_157_0 = c_157 := by decide +kernel
theorem cnonempty_157 : c_156.1.isEmpty = false := by decide
theorem crmax_157 : ((c_156.1.length - 1) / 157 == 0) = false := by decide
theorem ccoeffs_157 : binCountCoeffs18 (bins18For 1 157) ((c_156.1.length - 1) / 157) = cpref_157_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
