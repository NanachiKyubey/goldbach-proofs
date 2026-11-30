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

theorem crstep_31_1 : addCountBin18.loopR c_30 31 (1 + cpref_31_0.length) cseg_31_1 cr_31_0 = c_31 := by decide +kernel
theorem cnonempty_31 : c_30.1.isEmpty = false := by decide
theorem crmax_31 : ((c_30.1.length - 1) / 31 == 0) = false := by decide
theorem ccoeffs_31 : binCountCoeffs18 (bins18For 4 31) ((c_30.1.length - 1) / 31) = cpref_31_1 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs
