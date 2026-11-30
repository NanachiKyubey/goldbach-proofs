import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D134
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D135

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_95_2 : addCountBin18.loopR c_94 95 (1 + cpref_95_1.length) cseg_95_2 cr_95_1 = c_95 := by decide +kernel
theorem cnonempty_95 : c_94.1.isEmpty = false := by decide
theorem crmax_95 : ((c_94.1.length - 1) / 95 == 0) = false := by decide
theorem ccoeffs_95 : binCountCoeffs18 (bins18For 1 95) ((c_94.1.length - 1) / 95) = cpref_95_2 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
