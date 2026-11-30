import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D129

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_84_2 : addCountBin18.loopR c_83 84 (1 + cpref_84_1.length) cseg_84_2 cr_84_1 = c_84 := by decide +kernel
theorem cnonempty_84 : c_83.1.isEmpty = false := by decide
theorem crmax_84 : ((c_83.1.length - 1) / 84 == 0) = false := by decide
theorem ccoeffs_84 : binCountCoeffs18 (bins18For 1 84) ((c_83.1.length - 1) / 84) = cpref_84_2 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
