import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D137

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_100_2 : addCountBin18.loopR c_99 100 (1 + cpref_100_1.length) cseg_100_2 cr_100_1 = c_100 := by decide +kernel
theorem cnonempty_100 : c_99.1.isEmpty = false := by decide
theorem crmax_100 : ((c_99.1.length - 1) / 100 == 0) = false := by decide
theorem ccoeffs_100 : binCountCoeffs18 (bins18For 1 100) ((c_99.1.length - 1) / 100) = cpref_100_2 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
