import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_C_D4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

theorem crstep_22_2 : addCountBin18.loopR c_21 22 (1 + cpref_22_1.length) cseg_22_2 cr_22_1 = c_22 := by decide +kernel
theorem cnonempty_22 : c_21.1.isEmpty = false := by decide
theorem crmax_22 : ((c_21.1.length - 1) / 22 == 0) = false := by decide
theorem ccoeffs_22 : binCountCoeffs18 (bins18For 2 22) ((c_21.1.length - 1) / 22) = cpref_22_2 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs
