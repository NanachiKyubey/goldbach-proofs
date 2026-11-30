import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D162
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D163

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_169_1 : addCountBin18.loopR c_168 169 (1 + cpref_169_0.length) cseg_169_1 cr_169_0 = c_169 := by decide +kernel
theorem cnonempty_169 : c_168.1.isEmpty = false := by decide
theorem crmax_169 : ((c_168.1.length - 1) / 169 == 0) = false := by decide
theorem ccoeffs_169 : binCountCoeffs18 (bins18For 1 169) ((c_168.1.length - 1) / 169) = cpref_169_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
