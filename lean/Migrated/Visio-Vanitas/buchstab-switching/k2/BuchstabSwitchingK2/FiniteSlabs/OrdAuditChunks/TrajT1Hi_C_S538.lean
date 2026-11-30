import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D88
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D89

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_37_7 : addCountBin18.loopR c_36 37 (1 + cpref_37_6.length) cseg_37_7 cr_37_6 = c_37 := by decide +kernel
theorem cnonempty_37 : c_36.1.isEmpty = false := by decide
theorem crmax_37 : ((c_36.1.length - 1) / 37 == 0) = false := by decide
theorem ccoeffs_37 : binCountCoeffs18 (bins18For 1 37) ((c_36.1.length - 1) / 37) = cpref_37_7 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
