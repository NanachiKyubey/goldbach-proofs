import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D141
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D142

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_109_2 : addCountBin18.loopR c_108 109 (1 + cpref_109_1.length) cseg_109_2 cr_109_1 = c_109 := by decide +kernel
theorem cnonempty_109 : c_108.1.isEmpty = false := by decide
theorem crmax_109 : ((c_108.1.length - 1) / 109 == 0) = false := by decide
theorem ccoeffs_109 : binCountCoeffs18 (bins18For 1 109) ((c_108.1.length - 1) / 109) = cpref_109_2 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
