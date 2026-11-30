import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D159

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_158_1 : addCountBin18.loopR c_157 158 (1 + cpref_158_0.length) cseg_158_1 cr_158_0 = c_158 := by decide +kernel
theorem cnonempty_158 : c_157.1.isEmpty = false := by decide
theorem crmax_158 : ((c_157.1.length - 1) / 158 == 0) = false := by decide
theorem ccoeffs_158 : binCountCoeffs18 (bins18For 1 158) ((c_157.1.length - 1) / 158) = cpref_158_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
