import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_C_D1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

theorem crstep_30_1 : addCountBin18.loopR c_29 30 (1 + cpref_30_0.length) cseg_30_1 cr_30_0 = c_30 := by decide +kernel
theorem cnonempty_30 : c_29.1.isEmpty = false := by decide
theorem crmax_30 : ((c_29.1.length - 1) / 30 == 0) = false := by decide
theorem ccoeffs_30 : binCountCoeffs18 (bins18For 4 30) ((c_29.1.length - 1) / 30) = cpref_30_1 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs
