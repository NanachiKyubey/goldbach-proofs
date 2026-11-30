import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_C_D7

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

theorem crstep_23_2 : addCountBin18.loopR c_22 23 (1 + cpref_23_1.length) cseg_23_2 cr_23_1 = c_23 := by decide +kernel
theorem cnonempty_23 : c_22.1.isEmpty = false := by decide
theorem crmax_23 : ((c_22.1.length - 1) / 23 == 0) = false := by decide
theorem ccoeffs_23 : binCountCoeffs18 (bins18For 1 23) ((c_22.1.length - 1) / 23) = cpref_23_2 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs
