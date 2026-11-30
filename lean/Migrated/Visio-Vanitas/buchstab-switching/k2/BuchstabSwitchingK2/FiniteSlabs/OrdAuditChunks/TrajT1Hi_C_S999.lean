import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D166

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_180_1 : addCountBin18.loopR c_179 180 (1 + cpref_180_0.length) cseg_180_1 cr_180_0 = c_180 := by decide +kernel
theorem cnonempty_180 : c_179.1.isEmpty = false := by decide
theorem crmax_180 : ((c_179.1.length - 1) / 180 == 0) = false := by decide
theorem ccoeffs_180 : binCountCoeffs18 (bins18For 1 180) ((c_179.1.length - 1) / 180) = cpref_180_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
