import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D167

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_183_1 : addCountBin18.loopR c_182 183 (1 + cpref_183_0.length) cseg_183_1 cr_183_0 = c_183 := by decide +kernel
theorem cnonempty_183 : c_182.1.isEmpty = false := by decide
theorem crmax_183 : ((c_182.1.length - 1) / 183 == 0) = false := by decide
theorem ccoeffs_183 : binCountCoeffs18 (bins18For 1 183) ((c_182.1.length - 1) / 183) = cpref_183_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
