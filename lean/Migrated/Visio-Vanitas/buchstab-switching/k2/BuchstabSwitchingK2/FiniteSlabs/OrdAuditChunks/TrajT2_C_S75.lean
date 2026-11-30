import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_C_D6

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

theorem crstep_29_2 : addCountBin18.loopR c_28 29 (1 + cpref_29_1.length) cseg_29_2 cr_29_1 = c_29 := by decide +kernel
theorem cnonempty_29 : c_28.1.isEmpty = false := by decide
theorem crmax_29 : ((c_28.1.length - 1) / 29 == 0) = false := by decide
theorem ccoeffs_29 : binCountCoeffs18 (bins18For 2 29) ((c_28.1.length - 1) / 29) = cpref_29_2 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs
