import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D2
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_6_13 : addCountBin18.loopR c_5 6 (1 + cpref_6_12.length) cseg_6_13 cr_6_12 = c_6 := by decide +kernel
theorem cnonempty_6 : c_5.1.isEmpty = false := by decide
theorem crmax_6 : ((c_5.1.length - 1) / 6 == 0) = false := by decide
theorem ccoeffs_6 : binCountCoeffs18 (bins18For 1 6) ((c_5.1.length - 1) / 6) = cpref_6_13 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
