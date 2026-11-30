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

theorem crstep_24_1 : addCountBin18.loopR c_23 24 (1 + cpref_24_0.length) cseg_24_1 cr_24_0 = c_24 := by decide +kernel
theorem cnonempty_24 : c_23.1.isEmpty = false := by decide
theorem crmax_24 : ((c_23.1.length - 1) / 24 == 0) = false := by decide
theorem ccoeffs_24 : binCountCoeffs18 (bins18For 4 24) ((c_23.1.length - 1) / 24) = cpref_24_1 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs
