import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D127
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D128

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_81_3 : addCountBin18.loopR c_80 81 (1 + cpref_81_2.length) cseg_81_3 cr_81_2 = c_81 := by decide +kernel
theorem cnonempty_81 : c_80.1.isEmpty = false := by decide
theorem crmax_81 : ((c_80.1.length - 1) / 81 == 0) = false := by decide
theorem ccoeffs_81 : binCountCoeffs18 (bins18For 1 81) ((c_80.1.length - 1) / 81) = cpref_81_3 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
