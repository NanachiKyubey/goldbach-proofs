import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_C_D9

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

theorem crstep_29_1 : addCountBin18.loopR c_28 29 (1 + cpref_29_0.length) cseg_29_1 cr_29_0 = c_29 := by decide +kernel
theorem cnonempty_29 : c_28.1.isEmpty = false := by decide
theorem crmax_29 : ((c_28.1.length - 1) / 29 == 0) = false := by decide
theorem ccoeffs_29 : binCountCoeffs18 (bins18For 1 29) ((c_28.1.length - 1) / 29) = cpref_29_1 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs
