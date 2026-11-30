import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_C_D1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

theorem crstep_13_4 : addCountBin18.loopR c_12 13 (1 + cpref_13_3.length) cseg_13_4 cr_13_3 = c_13 := by decide +kernel
theorem cnonempty_13 : c_12.1.isEmpty = false := by decide
theorem crmax_13 : ((c_12.1.length - 1) / 13 == 0) = false := by decide
theorem ccoeffs_13 : binCountCoeffs18 (bins18For 2 13) ((c_12.1.length - 1) / 13) = cpref_13_4 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs
