import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D126

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_79_3 : addCountBin18.loopR c_78 79 (1 + cpref_79_2.length) cseg_79_3 cr_79_2 = c_79 := by decide +kernel
theorem cnonempty_79 : c_78.1.isEmpty = false := by decide
theorem crmax_79 : ((c_78.1.length - 1) / 79 == 0) = false := by decide
theorem ccoeffs_79 : binCountCoeffs18 (bins18For 1 79) ((c_78.1.length - 1) / 79) = cpref_79_3 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
