import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D160

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_162_1 : addCountBin18.loopR c_161 162 (1 + cpref_162_0.length) cseg_162_1 cr_162_0 = c_162 := by decide +kernel
theorem cnonempty_162 : c_161.1.isEmpty = false := by decide
theorem crmax_162 : ((c_161.1.length - 1) / 162 == 0) = false := by decide
theorem ccoeffs_162 : binCountCoeffs18 (bins18For 1 162) ((c_161.1.length - 1) / 162) = cpref_162_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
