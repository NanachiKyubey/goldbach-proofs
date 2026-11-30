import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D152

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_138_1 : addCountBin18.loopR c_137 138 (1 + cpref_138_0.length) cseg_138_1 cr_138_0 = c_138 := by decide +kernel
theorem cnonempty_138 : c_137.1.isEmpty = false := by decide
theorem crmax_138 : ((c_137.1.length - 1) / 138 == 0) = false := by decide
theorem ccoeffs_138 : binCountCoeffs18 (bins18For 1 138) ((c_137.1.length - 1) / 138) = cpref_138_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
