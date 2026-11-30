import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D157
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D158

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_154_1 : addCountBin18.loopR c_153 154 (1 + cpref_154_0.length) cseg_154_1 cr_154_0 = c_154 := by decide +kernel
theorem cnonempty_154 : c_153.1.isEmpty = false := by decide
theorem crmax_154 : ((c_153.1.length - 1) / 154 == 0) = false := by decide
theorem ccoeffs_154 : binCountCoeffs18 (bins18For 1 154) ((c_153.1.length - 1) / 154) = cpref_154_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
