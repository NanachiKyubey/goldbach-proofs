import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D147

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_122_1 : addCountBin18.loopR c_121 122 (1 + cpref_122_0.length) cseg_122_1 cr_122_0 = c_122 := by decide +kernel
theorem cnonempty_122 : c_121.1.isEmpty = false := by decide
theorem crmax_122 : ((c_121.1.length - 1) / 122 == 0) = false := by decide
theorem ccoeffs_122 : binCountCoeffs18 (bins18For 1 122) ((c_121.1.length - 1) / 122) = cpref_122_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
