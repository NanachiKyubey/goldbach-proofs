import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D149

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_129_1 : addCountBin18.loopR c_128 129 (1 + cpref_129_0.length) cseg_129_1 cr_129_0 = c_129 := by decide +kernel
theorem cnonempty_129 : c_128.1.isEmpty = false := by decide
theorem crmax_129 : ((c_128.1.length - 1) / 129 == 0) = false := by decide
theorem ccoeffs_129 : binCountCoeffs18 (bins18For 1 129) ((c_128.1.length - 1) / 129) = cpref_129_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
