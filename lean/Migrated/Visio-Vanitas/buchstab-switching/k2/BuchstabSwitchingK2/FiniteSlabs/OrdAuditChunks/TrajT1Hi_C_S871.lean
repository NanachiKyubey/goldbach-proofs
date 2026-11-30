import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D145

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_116_1 : addCountBin18.loopR c_115 116 (1 + cpref_116_0.length) cseg_116_1 cr_116_0 = c_116 := by decide +kernel
theorem cnonempty_116 : c_115.1.isEmpty = false := by decide
theorem crmax_116 : ((c_115.1.length - 1) / 116 == 0) = false := by decide
theorem ccoeffs_116 : binCountCoeffs18 (bins18For 1 116) ((c_115.1.length - 1) / 116) = cpref_116_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
