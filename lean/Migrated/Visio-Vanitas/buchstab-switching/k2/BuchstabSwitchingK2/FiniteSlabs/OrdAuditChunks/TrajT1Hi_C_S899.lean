import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D149
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D150

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_130_1 : addCountBin18.loopR c_129 130 (1 + cpref_130_0.length) cseg_130_1 cr_130_0 = c_130 := by decide +kernel
theorem cnonempty_130 : c_129.1.isEmpty = false := by decide
theorem crmax_130 : ((c_129.1.length - 1) / 130 == 0) = false := by decide
theorem ccoeffs_130 : binCountCoeffs18 (bins18For 1 130) ((c_129.1.length - 1) / 130) = cpref_130_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
