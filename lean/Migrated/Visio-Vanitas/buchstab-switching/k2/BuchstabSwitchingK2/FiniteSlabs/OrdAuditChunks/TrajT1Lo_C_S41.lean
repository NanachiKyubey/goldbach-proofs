import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_C_D3

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

theorem crstep_10_5 : addCountBin18.loopR c_9 10 (1 + cpref_10_4.length) cseg_10_5 cr_10_4 = c_10 := by decide +kernel
theorem cnonempty_10 : c_9.1.isEmpty = false := by decide
theorem crmax_10 : ((c_9.1.length - 1) / 10 == 0) = false := by decide
theorem ccoeffs_10 : binCountCoeffs18 (bins18For 1 10) ((c_9.1.length - 1) / 10) = cpref_10_5 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs
