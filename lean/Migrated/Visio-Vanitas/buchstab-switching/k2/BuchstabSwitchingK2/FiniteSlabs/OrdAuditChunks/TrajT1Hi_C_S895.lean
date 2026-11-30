import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D149

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_128_1 : addCountBin18.loopR c_127 128 (1 + cpref_128_0.length) cseg_128_1 cr_128_0 = c_128 := by decide +kernel
theorem cnonempty_128 : c_127.1.isEmpty = false := by decide
theorem crmax_128 : ((c_127.1.length - 1) / 128 == 0) = false := by decide
theorem ccoeffs_128 : binCountCoeffs18 (bins18For 1 128) ((c_127.1.length - 1) / 128) = cpref_128_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
