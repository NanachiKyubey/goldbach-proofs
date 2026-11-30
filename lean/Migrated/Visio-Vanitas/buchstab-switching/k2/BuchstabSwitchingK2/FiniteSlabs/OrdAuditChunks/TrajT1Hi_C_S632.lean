import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D104
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D105

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_51_5 : addCountBin18.loopR c_50 51 (1 + cpref_51_4.length) cseg_51_5 cr_51_4 = c_51 := by decide +kernel
theorem cnonempty_51 : c_50.1.isEmpty = false := by decide
theorem crmax_51 : ((c_50.1.length - 1) / 51 == 0) = false := by decide
theorem ccoeffs_51 : binCountCoeffs18 (bins18For 1 51) ((c_50.1.length - 1) / 51) = cpref_51_5 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
