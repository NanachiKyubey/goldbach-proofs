import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D161
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D162

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_166_1 : addCountBin18.loopR c_165 166 (1 + cpref_166_0.length) cseg_166_1 cr_166_0 = c_166 := by decide +kernel
theorem cnonempty_166 : c_165.1.isEmpty = false := by decide
theorem crmax_166 : ((c_165.1.length - 1) / 166 == 0) = false := by decide
theorem ccoeffs_166 : binCountCoeffs18 (bins18For 1 166) ((c_165.1.length - 1) / 166) = cpref_166_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
