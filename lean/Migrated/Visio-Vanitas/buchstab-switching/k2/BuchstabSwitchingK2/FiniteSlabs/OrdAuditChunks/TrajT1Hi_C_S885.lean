import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D147

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_123_1 : addCountBin18.loopR c_122 123 (1 + cpref_123_0.length) cseg_123_1 cr_123_0 = c_123 := by decide +kernel
theorem cnonempty_123 : c_122.1.isEmpty = false := by decide
theorem crmax_123 : ((c_122.1.length - 1) / 123 == 0) = false := by decide
theorem ccoeffs_123 : binCountCoeffs18 (bins18For 1 123) ((c_122.1.length - 1) / 123) = cpref_123_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
