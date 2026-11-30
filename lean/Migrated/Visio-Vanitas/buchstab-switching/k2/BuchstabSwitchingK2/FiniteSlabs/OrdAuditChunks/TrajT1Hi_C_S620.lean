import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D102
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D103

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_49_5 : addCountBin18.loopR c_48 49 (1 + cpref_49_4.length) cseg_49_5 cr_49_4 = c_49 := by decide +kernel
theorem cnonempty_49 : c_48.1.isEmpty = false := by decide
theorem crmax_49 : ((c_48.1.length - 1) / 49 == 0) = false := by decide
theorem ccoeffs_49 : binCountCoeffs18 (bins18For 1 49) ((c_48.1.length - 1) / 49) = cpref_49_5 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
