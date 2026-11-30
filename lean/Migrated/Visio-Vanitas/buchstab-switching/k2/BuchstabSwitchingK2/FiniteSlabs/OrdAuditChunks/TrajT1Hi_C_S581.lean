import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D95
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D97
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D96

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_43_6 : addCountBin18.loopR c_42 43 (1 + cpref_43_5.length) cseg_43_6 cr_43_5 = c_43 := by decide +kernel
theorem cnonempty_43 : c_42.1.isEmpty = false := by decide
theorem crmax_43 : ((c_42.1.length - 1) / 43 == 0) = false := by decide
theorem ccoeffs_43 : binCountCoeffs18 (bins18For 1 43) ((c_42.1.length - 1) / 43) = cpref_43_6 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
