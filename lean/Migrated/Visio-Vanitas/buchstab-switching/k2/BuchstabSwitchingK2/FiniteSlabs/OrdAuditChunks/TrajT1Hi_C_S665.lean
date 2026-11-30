import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D110
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D111

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_57_4 : addCountBin18.loopR c_56 57 (1 + cpref_57_3.length) cseg_57_4 cr_57_3 = c_57 := by decide +kernel
theorem cnonempty_57 : c_56.1.isEmpty = false := by decide
theorem crmax_57 : ((c_56.1.length - 1) / 57 == 0) = false := by decide
theorem ccoeffs_57 : binCountCoeffs18 (bins18For 1 57) ((c_56.1.length - 1) / 57) = cpref_57_4 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
