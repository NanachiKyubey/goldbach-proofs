import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_C_D0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

theorem crstep_25_1 : addCountBin18.loopR c_24 25 (1 + cpref_25_0.length) cseg_25_1 cr_25_0 = c_25 := by decide +kernel
theorem cnonempty_25 : c_24.1.isEmpty = false := by decide
theorem crmax_25 : ((c_24.1.length - 1) / 25 == 0) = false := by decide
theorem ccoeffs_25 : binCountCoeffs18 (bins18For 4 25) ((c_24.1.length - 1) / 25) = cpref_25_1 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs
