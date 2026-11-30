import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D142

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_110_2 : addCountBin18.loopR c_109 110 (1 + cpref_110_1.length) cseg_110_2 cr_110_1 = c_110 := by decide +kernel
theorem cnonempty_110 : c_109.1.isEmpty = false := by decide
theorem crmax_110 : ((c_109.1.length - 1) / 110 == 0) = false := by decide
theorem ccoeffs_110 : binCountCoeffs18 (bins18For 1 110) ((c_109.1.length - 1) / 110) = cpref_110_2 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
