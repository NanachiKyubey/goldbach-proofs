import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D163

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_171_1 : addCountBin18.loopR c_170 171 (1 + cpref_171_0.length) cseg_171_1 cr_171_0 = c_171 := by decide +kernel
theorem cnonempty_171 : c_170.1.isEmpty = false := by decide
theorem crmax_171 : ((c_170.1.length - 1) / 171 == 0) = false := by decide
theorem ccoeffs_171 : binCountCoeffs18 (bins18For 1 171) ((c_170.1.length - 1) / 171) = cpref_171_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
