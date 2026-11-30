import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D161

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_165_1 : addCountBin18.loopR c_164 165 (1 + cpref_165_0.length) cseg_165_1 cr_165_0 = c_165 := by decide +kernel
theorem cnonempty_165 : c_164.1.isEmpty = false := by decide
theorem crmax_165 : ((c_164.1.length - 1) / 165 == 0) = false := by decide
theorem ccoeffs_165 : binCountCoeffs18 (bins18For 1 165) ((c_164.1.length - 1) / 165) = cpref_165_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
