import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_C_D9

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

theorem crstep_49_1 : addCountBin18.loopR c_48 49 (1 + cpref_49_0.length) cseg_49_1 cr_49_0 = c_49 := by decide +kernel
theorem cnonempty_49 : c_48.1.isEmpty = false := by decide
theorem crmax_49 : ((c_48.1.length - 1) / 49 == 0) = false := by decide
theorem ccoeffs_49 : binCountCoeffs18 (bins18For 2 49) ((c_48.1.length - 1) / 49) = cpref_49_1 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs
