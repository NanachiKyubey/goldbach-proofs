import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D165
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D166

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_178_1 : addCountBin18.loopR c_177 178 (1 + cpref_178_0.length) cseg_178_1 cr_178_0 = c_178 := by decide +kernel
theorem cnonempty_178 : c_177.1.isEmpty = false := by decide
theorem crmax_178 : ((c_177.1.length - 1) / 178 == 0) = false := by decide
theorem ccoeffs_178 : binCountCoeffs18 (bins18For 1 178) ((c_177.1.length - 1) / 178) = cpref_178_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
