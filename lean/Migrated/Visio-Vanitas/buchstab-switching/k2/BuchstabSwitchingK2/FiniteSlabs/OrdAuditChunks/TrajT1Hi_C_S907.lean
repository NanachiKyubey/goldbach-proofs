import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D151

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_134_1 : addCountBin18.loopR c_133 134 (1 + cpref_134_0.length) cseg_134_1 cr_134_0 = c_134 := by decide +kernel
theorem cnonempty_134 : c_133.1.isEmpty = false := by decide
theorem crmax_134 : ((c_133.1.length - 1) / 134 == 0) = false := by decide
theorem ccoeffs_134 : binCountCoeffs18 (bins18For 1 134) ((c_133.1.length - 1) / 134) = cpref_134_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
