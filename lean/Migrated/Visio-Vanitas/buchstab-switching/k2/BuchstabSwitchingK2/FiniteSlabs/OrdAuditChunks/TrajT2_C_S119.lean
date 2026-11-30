import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_C_D9
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_C_D10

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

theorem crstep_51_1 : addCountBin18.loopR c_50 51 (1 + cpref_51_0.length) cseg_51_1 cr_51_0 = c_51 := by decide +kernel
theorem cnonempty_51 : c_50.1.isEmpty = false := by decide
theorem crmax_51 : ((c_50.1.length - 1) / 51 == 0) = false := by decide
theorem ccoeffs_51 : binCountCoeffs18 (bins18For 2 51) ((c_50.1.length - 1) / 51) = cpref_51_1 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs
