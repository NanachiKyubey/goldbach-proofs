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

theorem crstep_10_1 : addCountBin18.loopR c_9 10 (1 + cpref_10_0.length) cseg_10_1 cr_10_0 = c_10 := by decide +kernel
theorem cnonempty_10 : c_9.1.isEmpty = false := by decide
theorem crmax_10 : ((c_9.1.length - 1) / 10 == 0) = false := by decide
theorem ccoeffs_10 : binCountCoeffs18 (bins18For 2 10) ((c_9.1.length - 1) / 10) = cpref_10_1 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs
