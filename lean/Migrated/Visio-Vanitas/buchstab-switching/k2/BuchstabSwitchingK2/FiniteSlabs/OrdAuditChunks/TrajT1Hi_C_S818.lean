import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D136

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_98_2 : addCountBin18.loopR c_97 98 (1 + cpref_98_1.length) cseg_98_2 cr_98_1 = c_98 := by decide +kernel
theorem cnonempty_98 : c_97.1.isEmpty = false := by decide
theorem crmax_98 : ((c_97.1.length - 1) / 98 == 0) = false := by decide
theorem ccoeffs_98 : binCountCoeffs18 (bins18For 1 98) ((c_97.1.length - 1) / 98) = cpref_98_2 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
