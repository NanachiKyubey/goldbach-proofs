import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D154

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_143_1 : addCountBin18.loopR c_142 143 (1 + cpref_143_0.length) cseg_143_1 cr_143_0 = c_143 := by decide +kernel
theorem cnonempty_143 : c_142.1.isEmpty = false := by decide
theorem crmax_143 : ((c_142.1.length - 1) / 143 == 0) = false := by decide
theorem ccoeffs_143 : binCountCoeffs18 (bins18For 1 143) ((c_142.1.length - 1) / 143) = cpref_143_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
