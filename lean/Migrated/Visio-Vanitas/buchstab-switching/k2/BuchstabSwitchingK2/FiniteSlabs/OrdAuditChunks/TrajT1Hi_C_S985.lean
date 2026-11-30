import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D164

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_173_1 : addCountBin18.loopR c_172 173 (1 + cpref_173_0.length) cseg_173_1 cr_173_0 = c_173 := by decide +kernel
theorem cnonempty_173 : c_172.1.isEmpty = false := by decide
theorem crmax_173 : ((c_172.1.length - 1) / 173 == 0) = false := by decide
theorem ccoeffs_173 : binCountCoeffs18 (bins18For 1 173) ((c_172.1.length - 1) / 173) = cpref_173_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
