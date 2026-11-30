import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D153

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_140_1 : addCountBin18.loopR c_139 140 (1 + cpref_140_0.length) cseg_140_1 cr_140_0 = c_140 := by decide +kernel
theorem cnonempty_140 : c_139.1.isEmpty = false := by decide
theorem crmax_140 : ((c_139.1.length - 1) / 140 == 0) = false := by decide
theorem ccoeffs_140 : binCountCoeffs18 (bins18For 1 140) ((c_139.1.length - 1) / 140) = cpref_140_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
