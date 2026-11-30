import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_C_D1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

theorem crstep_52_1 : addCountBin18.loopR c_51 52 (1 + cpref_52_0.length) cseg_52_1 cr_52_0 = c_52 := by decide +kernel
theorem cnonempty_52 : c_51.1.isEmpty = false := by decide
theorem crmax_52 : ((c_51.1.length - 1) / 52 == 0) = false := by decide
theorem ccoeffs_52 : binCountCoeffs18 (bins18For 8 52) ((c_51.1.length - 1) / 52) = cpref_52_1 := by decide +kernel

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
