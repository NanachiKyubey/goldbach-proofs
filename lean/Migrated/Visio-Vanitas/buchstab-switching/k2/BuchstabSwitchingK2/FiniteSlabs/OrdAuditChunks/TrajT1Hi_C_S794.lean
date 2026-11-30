import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D132

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_90_2 : addCountBin18.loopR c_89 90 (1 + cpref_90_1.length) cseg_90_2 cr_90_1 = c_90 := by decide +kernel
theorem cnonempty_90 : c_89.1.isEmpty = false := by decide
theorem crmax_90 : ((c_89.1.length - 1) / 90 == 0) = false := by decide
theorem ccoeffs_90 : binCountCoeffs18 (bins18For 1 90) ((c_89.1.length - 1) / 90) = cpref_90_2 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
