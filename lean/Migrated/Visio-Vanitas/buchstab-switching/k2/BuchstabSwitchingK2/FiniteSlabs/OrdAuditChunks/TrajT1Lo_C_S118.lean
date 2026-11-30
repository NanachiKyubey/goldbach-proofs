import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_C_D9

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

theorem crstep_33_1 : addCountBin18.loopR c_32 33 (1 + cpref_33_0.length) cseg_33_1 cr_33_0 = c_33 := by decide +kernel
theorem cnonempty_33 : c_32.1.isEmpty = false := by decide
theorem crmax_33 : ((c_32.1.length - 1) / 33 == 0) = false := by decide
theorem ccoeffs_33 : binCountCoeffs18 (bins18For 1 33) ((c_32.1.length - 1) / 33) = cpref_33_1 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs
