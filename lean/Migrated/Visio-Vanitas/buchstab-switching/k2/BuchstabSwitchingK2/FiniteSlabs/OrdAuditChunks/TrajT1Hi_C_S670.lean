import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D111

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_58_4 : addCountBin18.loopR c_57 58 (1 + cpref_58_3.length) cseg_58_4 cr_58_3 = c_58 := by decide +kernel
theorem cnonempty_58 : c_57.1.isEmpty = false := by decide
theorem crmax_58 : ((c_57.1.length - 1) / 58 == 0) = false := by decide
theorem ccoeffs_58 : binCountCoeffs18 (bins18For 1 58) ((c_57.1.length - 1) / 58) = cpref_58_4 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
