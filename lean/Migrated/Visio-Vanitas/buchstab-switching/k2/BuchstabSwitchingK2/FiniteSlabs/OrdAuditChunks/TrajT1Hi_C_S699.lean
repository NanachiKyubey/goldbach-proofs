import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D116

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_64_3 : addCountBin18.loopR c_63 64 (1 + cpref_64_2.length) cseg_64_3 cr_64_2 = c_64 := by decide +kernel
theorem cnonempty_64 : c_63.1.isEmpty = false := by decide
theorem crmax_64 : ((c_63.1.length - 1) / 64 == 0) = false := by decide
theorem ccoeffs_64 : binCountCoeffs18 (bins18For 1 64) ((c_63.1.length - 1) / 64) = cpref_64_3 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
