import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_C_D10

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

theorem crstep_36_1 : addCountBin18.loopR c_35 36 (1 + cpref_36_0.length) cseg_36_1 cr_36_0 = c_36 := by decide +kernel
theorem cnonempty_36 : c_35.1.isEmpty = false := by decide
theorem crmax_36 : ((c_35.1.length - 1) / 36 == 0) = false := by decide
theorem ccoeffs_36 : binCountCoeffs18 (bins18For 1 36) ((c_35.1.length - 1) / 36) = cpref_36_1 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs
