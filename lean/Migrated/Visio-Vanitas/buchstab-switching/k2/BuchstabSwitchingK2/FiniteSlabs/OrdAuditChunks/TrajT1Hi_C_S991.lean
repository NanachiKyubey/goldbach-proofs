import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D165

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_176_1 : addCountBin18.loopR c_175 176 (1 + cpref_176_0.length) cseg_176_1 cr_176_0 = c_176 := by decide +kernel
theorem cnonempty_176 : c_175.1.isEmpty = false := by decide
theorem crmax_176 : ((c_175.1.length - 1) / 176 == 0) = false := by decide
theorem ccoeffs_176 : binCountCoeffs18 (bins18For 1 176) ((c_175.1.length - 1) / 176) = cpref_176_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
