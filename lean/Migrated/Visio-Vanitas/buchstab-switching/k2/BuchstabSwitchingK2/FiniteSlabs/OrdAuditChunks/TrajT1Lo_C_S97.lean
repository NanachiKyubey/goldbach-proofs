import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_C_D7
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_C_D8

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

theorem crstep_24_2 : addCountBin18.loopR c_23 24 (1 + cpref_24_1.length) cseg_24_2 cr_24_1 = c_24 := by decide +kernel
theorem cnonempty_24 : c_23.1.isEmpty = false := by decide
theorem crmax_24 : ((c_23.1.length - 1) / 24 == 0) = false := by decide
theorem ccoeffs_24 : binCountCoeffs18 (bins18For 1 24) ((c_23.1.length - 1) / 24) = cpref_24_2 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs
