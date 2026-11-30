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

theorem crstep_42_1 : addCountBin18.loopR c_41 42 (1 + cpref_42_0.length) cseg_42_1 cr_42_0 = c_42 := by decide +kernel
theorem cnonempty_42 : c_41.1.isEmpty = false := by decide
theorem crmax_42 : ((c_41.1.length - 1) / 42 == 0) = false := by decide
theorem ccoeffs_42 : binCountCoeffs18 (bins18For 1 42) ((c_41.1.length - 1) / 42) = cpref_42_1 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs
