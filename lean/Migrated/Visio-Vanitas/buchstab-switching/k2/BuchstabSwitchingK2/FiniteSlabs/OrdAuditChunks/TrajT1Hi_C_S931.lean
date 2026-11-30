import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D155

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_146_1 : addCountBin18.loopR c_145 146 (1 + cpref_146_0.length) cseg_146_1 cr_146_0 = c_146 := by decide +kernel
theorem cnonempty_146 : c_145.1.isEmpty = false := by decide
theorem crmax_146 : ((c_145.1.length - 1) / 146 == 0) = false := by decide
theorem ccoeffs_146 : binCountCoeffs18 (bins18For 1 146) ((c_145.1.length - 1) / 146) = cpref_146_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
