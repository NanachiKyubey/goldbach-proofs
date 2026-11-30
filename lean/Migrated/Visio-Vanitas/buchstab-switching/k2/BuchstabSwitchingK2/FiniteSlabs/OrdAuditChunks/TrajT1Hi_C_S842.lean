import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D140

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_106_2 : addCountBin18.loopR c_105 106 (1 + cpref_106_1.length) cseg_106_2 cr_106_1 = c_106 := by decide +kernel
theorem cnonempty_106 : c_105.1.isEmpty = false := by decide
theorem crmax_106 : ((c_105.1.length - 1) / 106 == 0) = false := by decide
theorem ccoeffs_106 : binCountCoeffs18 (bins18For 1 106) ((c_105.1.length - 1) / 106) = cpref_106_2 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
