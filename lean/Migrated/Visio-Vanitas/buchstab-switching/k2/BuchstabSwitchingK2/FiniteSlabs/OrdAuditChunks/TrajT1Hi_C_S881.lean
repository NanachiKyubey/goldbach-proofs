import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D146
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D147

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_121_1 : addCountBin18.loopR c_120 121 (1 + cpref_121_0.length) cseg_121_1 cr_121_0 = c_121 := by decide +kernel
theorem cnonempty_121 : c_120.1.isEmpty = false := by decide
theorem crmax_121 : ((c_120.1.length - 1) / 121 == 0) = false := by decide
theorem ccoeffs_121 : binCountCoeffs18 (bins18For 1 121) ((c_120.1.length - 1) / 121) = cpref_121_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
