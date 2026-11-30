import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D155
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D156

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_148_1 : addCountBin18.loopR c_147 148 (1 + cpref_148_0.length) cseg_148_1 cr_148_0 = c_148 := by decide +kernel
theorem cnonempty_148 : c_147.1.isEmpty = false := by decide
theorem crmax_148 : ((c_147.1.length - 1) / 148 == 0) = false := by decide
theorem ccoeffs_148 : binCountCoeffs18 (bins18For 1 148) ((c_147.1.length - 1) / 148) = cpref_148_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
