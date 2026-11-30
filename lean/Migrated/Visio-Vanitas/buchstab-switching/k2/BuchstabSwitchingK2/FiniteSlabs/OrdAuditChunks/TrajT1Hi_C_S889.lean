import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D148

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_125_1 : addCountBin18.loopR c_124 125 (1 + cpref_125_0.length) cseg_125_1 cr_125_0 = c_125 := by decide +kernel
theorem cnonempty_125 : c_124.1.isEmpty = false := by decide
theorem crmax_125 : ((c_124.1.length - 1) / 125 == 0) = false := by decide
theorem ccoeffs_125 : binCountCoeffs18 (bins18For 1 125) ((c_124.1.length - 1) / 125) = cpref_125_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
