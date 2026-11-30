import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D1
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_5_5 : addCountBin18.loopR c_4 5 (1 + cpref_5_4.length) cseg_5_5 cr_5_4 = c_5 := by decide +kernel
theorem cnonempty_5 : c_4.1.isEmpty = false := by decide
theorem crmax_5 : ((c_4.1.length - 1) / 5 == 0) = false := by decide
theorem ccoeffs_5 : binCountCoeffs18 (bins18For 1 5) ((c_4.1.length - 1) / 5) = cpref_5_5 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
