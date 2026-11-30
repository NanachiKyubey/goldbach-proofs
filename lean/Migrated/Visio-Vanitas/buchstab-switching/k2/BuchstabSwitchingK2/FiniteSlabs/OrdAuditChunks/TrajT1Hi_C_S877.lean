import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D146

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_119_1 : addCountBin18.loopR c_118 119 (1 + cpref_119_0.length) cseg_119_1 cr_119_0 = c_119 := by decide +kernel
theorem cnonempty_119 : c_118.1.isEmpty = false := by decide
theorem crmax_119 : ((c_118.1.length - 1) / 119 == 0) = false := by decide
theorem ccoeffs_119 : binCountCoeffs18 (bins18For 1 119) ((c_118.1.length - 1) / 119) = cpref_119_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
