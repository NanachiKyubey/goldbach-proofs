import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D156

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_149_1 : addCountBin18.loopR c_148 149 (1 + cpref_149_0.length) cseg_149_1 cr_149_0 = c_149 := by decide +kernel
theorem cnonempty_149 : c_148.1.isEmpty = false := by decide
theorem crmax_149 : ((c_148.1.length - 1) / 149 == 0) = false := by decide
theorem ccoeffs_149 : binCountCoeffs18 (bins18For 1 149) ((c_148.1.length - 1) / 149) = cpref_149_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
