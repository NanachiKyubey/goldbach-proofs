import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_C_D0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

theorem crstep_5_2 : addCountBin18.loopR c_4 5 (1 + cpref_5_1.length) cseg_5_2 cr_5_1 = c_5 := by decide +kernel
theorem cnonempty_5 : c_4.1.isEmpty = false := by decide
theorem crmax_5 : ((c_4.1.length - 1) / 5 == 0) = false := by decide
theorem ccoeffs_5 : binCountCoeffs18 (bins18For 1 5) ((c_4.1.length - 1) / 5) = cpref_5_2 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs
