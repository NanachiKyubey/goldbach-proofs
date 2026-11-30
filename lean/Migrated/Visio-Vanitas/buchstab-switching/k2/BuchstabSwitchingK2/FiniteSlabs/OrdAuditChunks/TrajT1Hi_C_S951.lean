import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D158

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_156_1 : addCountBin18.loopR c_155 156 (1 + cpref_156_0.length) cseg_156_1 cr_156_0 = c_156 := by decide +kernel
theorem cnonempty_156 : c_155.1.isEmpty = false := by decide
theorem crmax_156 : ((c_155.1.length - 1) / 156 == 0) = false := by decide
theorem ccoeffs_156 : binCountCoeffs18 (bins18For 1 156) ((c_155.1.length - 1) / 156) = cpref_156_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
