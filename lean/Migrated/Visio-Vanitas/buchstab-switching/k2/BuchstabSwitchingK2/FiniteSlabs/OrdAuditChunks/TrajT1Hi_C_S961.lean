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

theorem crstep_161_1 : addCountBin18.loopR c_160 161 (1 + cpref_161_0.length) cseg_161_1 cr_161_0 = c_161 := by decide +kernel
theorem cnonempty_161 : c_160.1.isEmpty = false := by decide
theorem crmax_161 : ((c_160.1.length - 1) / 161 == 0) = false := by decide
theorem ccoeffs_161 : binCountCoeffs18 (bins18For 1 161) ((c_160.1.length - 1) / 161) = cpref_161_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
