import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_C_D0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_C_D1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

theorem crstep_26_1 : addCountBin18.loopR c_25 26 (1 + cpref_26_0.length) cseg_26_1 cr_26_0 = c_26 := by decide +kernel
theorem cnonempty_26 : c_25.1.isEmpty = false := by decide
theorem crmax_26 : ((c_25.1.length - 1) / 26 == 0) = false := by decide
theorem ccoeffs_26 : binCountCoeffs18 (bins18For 4 26) ((c_25.1.length - 1) / 26) = cpref_26_1 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs
