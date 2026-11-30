import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D128

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_82_2 : addCountBin18.loopR c_81 82 (1 + cpref_82_1.length) cseg_82_2 cr_82_1 = c_82 := by decide +kernel
theorem cnonempty_82 : c_81.1.isEmpty = false := by decide
theorem crmax_82 : ((c_81.1.length - 1) / 82 == 0) = false := by decide
theorem ccoeffs_82 : binCountCoeffs18 (bins18For 1 82) ((c_81.1.length - 1) / 82) = cpref_82_2 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
