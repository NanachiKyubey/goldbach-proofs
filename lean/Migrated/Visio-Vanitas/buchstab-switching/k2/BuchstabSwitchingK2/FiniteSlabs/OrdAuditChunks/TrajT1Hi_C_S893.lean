import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D148
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D149

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_127_1 : addCountBin18.loopR c_126 127 (1 + cpref_127_0.length) cseg_127_1 cr_127_0 = c_127 := by decide +kernel
theorem cnonempty_127 : c_126.1.isEmpty = false := by decide
theorem crmax_127 : ((c_126.1.length - 1) / 127 == 0) = false := by decide
theorem ccoeffs_127 : binCountCoeffs18 (bins18For 1 127) ((c_126.1.length - 1) / 127) = cpref_127_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
