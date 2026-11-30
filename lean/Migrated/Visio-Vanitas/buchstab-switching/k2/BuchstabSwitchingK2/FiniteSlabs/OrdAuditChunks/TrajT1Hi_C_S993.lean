import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D165

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_177_1 : addCountBin18.loopR c_176 177 (1 + cpref_177_0.length) cseg_177_1 cr_177_0 = c_177 := by decide +kernel
theorem cnonempty_177 : c_176.1.isEmpty = false := by decide
theorem crmax_177 : ((c_176.1.length - 1) / 177 == 0) = false := by decide
theorem ccoeffs_177 : binCountCoeffs18 (bins18For 1 177) ((c_176.1.length - 1) / 177) = cpref_177_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
