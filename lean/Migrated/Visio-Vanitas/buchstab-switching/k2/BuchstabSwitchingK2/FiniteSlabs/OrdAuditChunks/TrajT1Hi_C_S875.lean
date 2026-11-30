import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D145
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D146

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_118_1 : addCountBin18.loopR c_117 118 (1 + cpref_118_0.length) cseg_118_1 cr_118_0 = c_118 := by decide +kernel
theorem cnonempty_118 : c_117.1.isEmpty = false := by decide
theorem crmax_118 : ((c_117.1.length - 1) / 118 == 0) = false := by decide
theorem ccoeffs_118 : binCountCoeffs18 (bins18For 1 118) ((c_117.1.length - 1) / 118) = cpref_118_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
