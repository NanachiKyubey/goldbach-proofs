import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_C_D4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

theorem crstep_12_4 : addCountBin18.loopR c_11 12 (1 + cpref_12_3.length) cseg_12_4 cr_12_3 = c_12 := by decide +kernel
theorem cnonempty_12 : c_11.1.isEmpty = false := by decide
theorem crmax_12 : ((c_11.1.length - 1) / 12 == 0) = false := by decide
theorem ccoeffs_12 : binCountCoeffs18 (bins18For 1 12) ((c_11.1.length - 1) / 12) = cpref_12_4 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs
