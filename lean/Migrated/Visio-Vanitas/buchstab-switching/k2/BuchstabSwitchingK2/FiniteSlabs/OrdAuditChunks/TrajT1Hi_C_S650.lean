import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D107
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D108

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_54_5 : addCountBin18.loopR c_53 54 (1 + cpref_54_4.length) cseg_54_5 cr_54_4 = c_54 := by decide +kernel
theorem cnonempty_54 : c_53.1.isEmpty = false := by decide
theorem crmax_54 : ((c_53.1.length - 1) / 54 == 0) = false := by decide
theorem ccoeffs_54 : binCountCoeffs18 (bins18For 1 54) ((c_53.1.length - 1) / 54) = cpref_54_5 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
