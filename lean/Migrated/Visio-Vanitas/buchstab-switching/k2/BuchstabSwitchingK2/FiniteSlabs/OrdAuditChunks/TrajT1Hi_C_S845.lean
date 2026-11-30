import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D140
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D141

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_107_2 : addCountBin18.loopR c_106 107 (1 + cpref_107_1.length) cseg_107_2 cr_107_1 = c_107 := by decide +kernel
theorem cnonempty_107 : c_106.1.isEmpty = false := by decide
theorem crmax_107 : ((c_106.1.length - 1) / 107 == 0) = false := by decide
theorem ccoeffs_107 : binCountCoeffs18 (bins18For 1 107) ((c_106.1.length - 1) / 107) = cpref_107_2 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
