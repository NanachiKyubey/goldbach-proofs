import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D166
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D167

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_181_1 : addCountBin18.loopR c_180 181 (1 + cpref_181_0.length) cseg_181_1 cr_181_0 = c_181 := by decide +kernel
theorem cnonempty_181 : c_180.1.isEmpty = false := by decide
theorem crmax_181 : ((c_180.1.length - 1) / 181 == 0) = false := by decide
theorem ccoeffs_181 : binCountCoeffs18 (bins18For 1 181) ((c_180.1.length - 1) / 181) = cpref_181_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
