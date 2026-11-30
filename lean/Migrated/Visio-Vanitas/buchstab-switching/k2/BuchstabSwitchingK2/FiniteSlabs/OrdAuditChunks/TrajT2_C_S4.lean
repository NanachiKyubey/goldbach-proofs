import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_C_D0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

theorem crstep_9_1 : addCountBin18.loopR c_8 9 (1 + cpref_9_0.length) cseg_9_1 cr_9_0 = c_9 := by decide +kernel
theorem cnonempty_9 : c_8.1.isEmpty = false := by decide
theorem crmax_9 : ((c_8.1.length - 1) / 9 == 0) = false := by decide
theorem ccoeffs_9 : binCountCoeffs18 (bins18For 2 9) ((c_8.1.length - 1) / 9) = cpref_9_1 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs
