import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D34
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D38

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_13_22 : addCountBin18.loopR c_12 13 (1 + cpref_13_21.length) cseg_13_22 cr_13_21 = c_13 := by decide +kernel
theorem cnonempty_13 : c_12.1.isEmpty = false := by decide
theorem crmax_13 : ((c_12.1.length - 1) / 13 == 0) = false := by decide
theorem ccoeffs_13 : binCountCoeffs18 (bins18For 1 13) ((c_12.1.length - 1) / 13) = cpref_13_22 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
