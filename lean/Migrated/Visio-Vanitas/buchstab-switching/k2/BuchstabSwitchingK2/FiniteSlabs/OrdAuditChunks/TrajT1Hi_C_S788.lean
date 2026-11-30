import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D131

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_88_2 : addCountBin18.loopR c_87 88 (1 + cpref_88_1.length) cseg_88_2 cr_88_1 = c_88 := by decide +kernel
theorem cnonempty_88 : c_87.1.isEmpty = false := by decide
theorem crmax_88 : ((c_87.1.length - 1) / 88 == 0) = false := by decide
theorem ccoeffs_88 : binCountCoeffs18 (bins18For 1 88) ((c_87.1.length - 1) / 88) = cpref_88_2 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
