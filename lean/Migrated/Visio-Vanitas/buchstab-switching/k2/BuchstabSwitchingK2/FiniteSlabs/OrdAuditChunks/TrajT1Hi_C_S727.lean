import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D120
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D121

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_71_3 : addCountBin18.loopR c_70 71 (1 + cpref_71_2.length) cseg_71_3 cr_71_2 = c_71 := by decide +kernel
theorem cnonempty_71 : c_70.1.isEmpty = false := by decide
theorem crmax_71 : ((c_70.1.length - 1) / 71 == 0) = false := by decide
theorem ccoeffs_71 : binCountCoeffs18 (bins18For 1 71) ((c_70.1.length - 1) / 71) = cpref_71_3 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
