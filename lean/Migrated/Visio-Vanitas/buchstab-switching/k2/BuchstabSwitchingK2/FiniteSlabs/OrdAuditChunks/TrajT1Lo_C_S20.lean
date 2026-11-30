import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_C_D1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

theorem crstep_7_8 : addCountBin18.loopR c_6 7 (1 + cpref_7_7.length) cseg_7_8 cr_7_7 = c_7 := by decide +kernel
theorem cnonempty_7 : c_6.1.isEmpty = false := by decide
theorem crmax_7 : ((c_6.1.length - 1) / 7 == 0) = false := by decide
theorem ccoeffs_7 : binCountCoeffs18 (bins18For 1 7) ((c_6.1.length - 1) / 7) = cpref_7_8 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs
