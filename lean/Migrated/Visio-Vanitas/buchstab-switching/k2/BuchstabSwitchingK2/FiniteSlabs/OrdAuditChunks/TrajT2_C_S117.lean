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

theorem crstep_50_1 : addCountBin18.loopR c_49 50 (1 + cpref_50_0.length) cseg_50_1 cr_50_0 = c_50 := by decide +kernel
theorem cnonempty_50 : c_49.1.isEmpty = false := by decide
theorem crmax_50 : ((c_49.1.length - 1) / 50 == 0) = false := by decide
theorem ccoeffs_50 : binCountCoeffs18 (bins18For 2 50) ((c_49.1.length - 1) / 50) = cpref_50_1 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs
