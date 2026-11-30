import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D124

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_76_3 : addCountBin18.loopR c_75 76 (1 + cpref_76_2.length) cseg_76_3 cr_76_2 = c_76 := by decide +kernel
theorem cnonempty_76 : c_75.1.isEmpty = false := by decide
theorem crmax_76 : ((c_75.1.length - 1) / 76 == 0) = false := by decide
theorem ccoeffs_76 : binCountCoeffs18 (bins18For 1 76) ((c_75.1.length - 1) / 76) = cpref_76_3 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
