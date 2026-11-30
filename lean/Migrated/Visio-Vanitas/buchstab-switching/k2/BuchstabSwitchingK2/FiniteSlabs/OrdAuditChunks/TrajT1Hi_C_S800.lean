import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D133

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_92_2 : addCountBin18.loopR c_91 92 (1 + cpref_92_1.length) cseg_92_2 cr_92_1 = c_92 := by decide +kernel
theorem cnonempty_92 : c_91.1.isEmpty = false := by decide
theorem crmax_92 : ((c_91.1.length - 1) / 92 == 0) = false := by decide
theorem ccoeffs_92 : binCountCoeffs18 (bins18For 1 92) ((c_91.1.length - 1) / 92) = cpref_92_2 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
