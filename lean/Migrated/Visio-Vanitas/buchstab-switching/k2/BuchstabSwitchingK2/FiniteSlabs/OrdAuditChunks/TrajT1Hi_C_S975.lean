import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D162

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_168_1 : addCountBin18.loopR c_167 168 (1 + cpref_168_0.length) cseg_168_1 cr_168_0 = c_168 := by decide +kernel
theorem cnonempty_168 : c_167.1.isEmpty = false := by decide
theorem crmax_168 : ((c_167.1.length - 1) / 168 == 0) = false := by decide
theorem ccoeffs_168 : binCountCoeffs18 (bins18For 1 168) ((c_167.1.length - 1) / 168) = cpref_168_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
