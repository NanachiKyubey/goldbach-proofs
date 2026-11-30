import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D77
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D79

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_30_9 : addCountBin18.loopR c_29 30 (1 + cpref_30_8.length) cseg_30_9 cr_30_8 = c_30 := by decide +kernel
theorem cnonempty_30 : c_29.1.isEmpty = false := by decide
theorem crmax_30 : ((c_29.1.length - 1) / 30 == 0) = false := by decide
theorem ccoeffs_30 : binCountCoeffs18 (bins18For 1 30) ((c_29.1.length - 1) / 30) = cpref_30_9 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
