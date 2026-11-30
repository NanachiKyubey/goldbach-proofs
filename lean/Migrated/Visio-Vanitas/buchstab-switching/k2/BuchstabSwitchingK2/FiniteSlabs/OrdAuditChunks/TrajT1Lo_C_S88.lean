import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_C_D7

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

theorem crstep_21_2 : addCountBin18.loopR c_20 21 (1 + cpref_21_1.length) cseg_21_2 cr_21_1 = c_21 := by decide +kernel
theorem cnonempty_21 : c_20.1.isEmpty = false := by decide
theorem crmax_21 : ((c_20.1.length - 1) / 21 == 0) = false := by decide
theorem ccoeffs_21 : binCountCoeffs18 (bins18For 1 21) ((c_20.1.length - 1) / 21) = cpref_21_2 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs
