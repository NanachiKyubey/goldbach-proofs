import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_C_D8

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

theorem crstep_25_2 : addCountBin18.loopR c_24 25 (1 + cpref_25_1.length) cseg_25_2 cr_25_1 = c_25 := by decide +kernel
theorem cnonempty_25 : c_24.1.isEmpty = false := by decide
theorem crmax_25 : ((c_24.1.length - 1) / 25 == 0) = false := by decide
theorem ccoeffs_25 : binCountCoeffs18 (bins18For 1 25) ((c_24.1.length - 1) / 25) = cpref_25_2 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs
