import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D152
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D153

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_139_1 : addCountBin18.loopR c_138 139 (1 + cpref_139_0.length) cseg_139_1 cr_139_0 = c_139 := by decide +kernel
theorem cnonempty_139 : c_138.1.isEmpty = false := by decide
theorem crmax_139 : ((c_138.1.length - 1) / 139 == 0) = false := by decide
theorem ccoeffs_139 : binCountCoeffs18 (bins18For 1 139) ((c_138.1.length - 1) / 139) = cpref_139_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
