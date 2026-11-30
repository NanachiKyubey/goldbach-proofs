import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D160
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D161

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_163_1 : addCountBin18.loopR c_162 163 (1 + cpref_163_0.length) cseg_163_1 cr_163_0 = c_163 := by decide +kernel
theorem cnonempty_163 : c_162.1.isEmpty = false := by decide
theorem crmax_163 : ((c_162.1.length - 1) / 163 == 0) = false := by decide
theorem ccoeffs_163 : binCountCoeffs18 (bins18For 1 163) ((c_162.1.length - 1) / 163) = cpref_163_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
