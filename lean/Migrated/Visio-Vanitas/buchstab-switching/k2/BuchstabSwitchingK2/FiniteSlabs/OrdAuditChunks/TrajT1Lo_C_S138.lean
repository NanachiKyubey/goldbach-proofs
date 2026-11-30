import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_C_D11

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

theorem crstep_43_1 : addCountBin18.loopR c_42 43 (1 + cpref_43_0.length) cseg_43_1 cr_43_0 = c_43 := by decide +kernel
theorem cnonempty_43 : c_42.1.isEmpty = false := by decide
theorem crmax_43 : ((c_42.1.length - 1) / 43 == 0) = false := by decide
theorem ccoeffs_43 : binCountCoeffs18 (bins18For 1 43) ((c_42.1.length - 1) / 43) = cpref_43_1 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs
