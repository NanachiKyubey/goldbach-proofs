import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D163
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D164

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_172_1 : addCountBin18.loopR c_171 172 (1 + cpref_172_0.length) cseg_172_1 cr_172_0 = c_172 := by decide +kernel
theorem cnonempty_172 : c_171.1.isEmpty = false := by decide
theorem crmax_172 : ((c_171.1.length - 1) / 172 == 0) = false := by decide
theorem ccoeffs_172 : binCountCoeffs18 (bins18For 1 172) ((c_171.1.length - 1) / 172) = cpref_172_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
