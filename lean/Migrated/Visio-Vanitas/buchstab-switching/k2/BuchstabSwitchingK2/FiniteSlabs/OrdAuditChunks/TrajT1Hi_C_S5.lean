import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_4_2 : addCountBin18.loopR c_3 4 (1 + cpref_4_1.length) cseg_4_2 cr_4_1 = c_4 := by decide +kernel
theorem cnonempty_4 : c_3.1.isEmpty = false := by decide
theorem crmax_4 : ((c_3.1.length - 1) / 4 == 0) = false := by decide
theorem ccoeffs_4 : binCountCoeffs18 (bins18For 1 4) ((c_3.1.length - 1) / 4) = cpref_4_2 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
