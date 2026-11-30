import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D20
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D25

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_10_29 : addCountBin18.loopR c_9 10 (1 + cpref_10_28.length) cseg_10_29 cr_10_28 = c_10 := by decide +kernel
theorem cnonempty_10 : c_9.1.isEmpty = false := by decide
theorem crmax_10 : ((c_9.1.length - 1) / 10 == 0) = false := by decide
theorem ccoeffs_10 : binCountCoeffs18 (bins18For 1 10) ((c_9.1.length - 1) / 10) = cpref_10_29 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
