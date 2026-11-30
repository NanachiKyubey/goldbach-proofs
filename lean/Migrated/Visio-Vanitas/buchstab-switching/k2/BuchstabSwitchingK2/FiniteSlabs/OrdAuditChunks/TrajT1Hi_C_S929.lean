import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D154
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D155

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_145_1 : addCountBin18.loopR c_144 145 (1 + cpref_145_0.length) cseg_145_1 cr_145_0 = c_145 := by decide +kernel
theorem cnonempty_145 : c_144.1.isEmpty = false := by decide
theorem crmax_145 : ((c_144.1.length - 1) / 145 == 0) = false := by decide
theorem ccoeffs_145 : binCountCoeffs18 (bins18For 1 145) ((c_144.1.length - 1) / 145) = cpref_145_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
