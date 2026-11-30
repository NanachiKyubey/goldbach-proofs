import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D123
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D124

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_75_3 : addCountBin18.loopR c_74 75 (1 + cpref_75_2.length) cseg_75_3 cr_75_2 = c_75 := by decide +kernel
theorem cnonempty_75 : c_74.1.isEmpty = false := by decide
theorem crmax_75 : ((c_74.1.length - 1) / 75 == 0) = false := by decide
theorem ccoeffs_75 : binCountCoeffs18 (bins18For 1 75) ((c_74.1.length - 1) / 75) = cpref_75_3 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
