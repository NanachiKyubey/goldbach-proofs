import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_C_D5

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

theorem crstep_15_3 : addCountBin18.loopR c_14 15 (1 + cpref_15_2.length) cseg_15_3 cr_15_2 = c_15 := by decide +kernel
theorem cnonempty_15 : c_14.1.isEmpty = false := by decide
theorem crmax_15 : ((c_14.1.length - 1) / 15 == 0) = false := by decide
theorem ccoeffs_15 : binCountCoeffs18 (bins18For 1 15) ((c_14.1.length - 1) / 15) = cpref_15_3 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs
