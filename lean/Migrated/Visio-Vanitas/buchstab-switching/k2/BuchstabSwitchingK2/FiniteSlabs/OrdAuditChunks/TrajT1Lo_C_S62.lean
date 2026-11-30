import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_C_D4
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_C_D5

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

theorem crstep_14_4 : addCountBin18.loopR c_13 14 (1 + cpref_14_3.length) cseg_14_4 cr_14_3 = c_14 := by decide +kernel
theorem cnonempty_14 : c_13.1.isEmpty = false := by decide
theorem crmax_14 : ((c_13.1.length - 1) / 14 == 0) = false := by decide
theorem ccoeffs_14 : binCountCoeffs18 (bins18For 1 14) ((c_13.1.length - 1) / 14) = cpref_14_4 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs
