import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D141

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_108_2 : addCountBin18.loopR c_107 108 (1 + cpref_108_1.length) cseg_108_2 cr_108_1 = c_108 := by decide +kernel
theorem cnonempty_108 : c_107.1.isEmpty = false := by decide
theorem crmax_108 : ((c_107.1.length - 1) / 108 == 0) = false := by decide
theorem ccoeffs_108 : binCountCoeffs18 (bins18For 1 108) ((c_107.1.length - 1) / 108) = cpref_108_2 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
