import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D147
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D148

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_124_1 : addCountBin18.loopR c_123 124 (1 + cpref_124_0.length) cseg_124_1 cr_124_0 = c_124 := by decide +kernel
theorem cnonempty_124 : c_123.1.isEmpty = false := by decide
theorem crmax_124 : ((c_123.1.length - 1) / 124 == 0) = false := by decide
theorem ccoeffs_124 : binCountCoeffs18 (bins18For 1 124) ((c_123.1.length - 1) / 124) = cpref_124_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
