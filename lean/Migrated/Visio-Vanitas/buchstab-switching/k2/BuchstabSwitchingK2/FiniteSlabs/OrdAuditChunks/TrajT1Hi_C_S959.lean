import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D159
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D160

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_160_1 : addCountBin18.loopR c_159 160 (1 + cpref_160_0.length) cseg_160_1 cr_160_0 = c_160 := by decide +kernel
theorem cnonempty_160 : c_159.1.isEmpty = false := by decide
theorem crmax_160 : ((c_159.1.length - 1) / 160 == 0) = false := by decide
theorem ccoeffs_160 : binCountCoeffs18 (bins18For 1 160) ((c_159.1.length - 1) / 160) = cpref_160_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
