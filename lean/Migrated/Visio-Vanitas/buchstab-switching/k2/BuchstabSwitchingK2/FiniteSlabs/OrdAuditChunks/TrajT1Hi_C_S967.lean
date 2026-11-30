import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D161

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_164_1 : addCountBin18.loopR c_163 164 (1 + cpref_164_0.length) cseg_164_1 cr_164_0 = c_164 := by decide +kernel
theorem cnonempty_164 : c_163.1.isEmpty = false := by decide
theorem crmax_164 : ((c_163.1.length - 1) / 164 == 0) = false := by decide
theorem ccoeffs_164 : binCountCoeffs18 (bins18For 1 164) ((c_163.1.length - 1) / 164) = cpref_164_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
