import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D117
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D118

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_66_3 : addCountBin18.loopR c_65 66 (1 + cpref_66_2.length) cseg_66_3 cr_66_2 = c_66 := by decide +kernel
theorem cnonempty_66 : c_65.1.isEmpty = false := by decide
theorem crmax_66 : ((c_65.1.length - 1) / 66 == 0) = false := by decide
theorem ccoeffs_66 : binCountCoeffs18 (bins18For 1 66) ((c_65.1.length - 1) / 66) = cpref_66_3 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
