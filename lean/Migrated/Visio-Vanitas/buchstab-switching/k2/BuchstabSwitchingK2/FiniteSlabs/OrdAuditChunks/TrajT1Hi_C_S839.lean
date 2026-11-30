import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D139
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D140

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_105_2 : addCountBin18.loopR c_104 105 (1 + cpref_105_1.length) cseg_105_2 cr_105_1 = c_105 := by decide +kernel
theorem cnonempty_105 : c_104.1.isEmpty = false := by decide
theorem crmax_105 : ((c_104.1.length - 1) / 105 == 0) = false := by decide
theorem ccoeffs_105 : binCountCoeffs18 (bins18For 1 105) ((c_104.1.length - 1) / 105) = cpref_105_2 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
