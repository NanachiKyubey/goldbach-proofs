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

theorem crstep_41_1 : addCountBin18.loopR c_40 41 (1 + cpref_41_0.length) cseg_41_1 cr_41_0 = c_41 := by decide +kernel
theorem cnonempty_41 : c_40.1.isEmpty = false := by decide
theorem crmax_41 : ((c_40.1.length - 1) / 41 == 0) = false := by decide
theorem ccoeffs_41 : binCountCoeffs18 (bins18For 1 41) ((c_40.1.length - 1) / 41) = cpref_41_1 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs
