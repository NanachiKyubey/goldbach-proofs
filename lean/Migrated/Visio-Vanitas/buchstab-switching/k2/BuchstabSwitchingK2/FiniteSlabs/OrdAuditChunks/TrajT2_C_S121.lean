import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_C_D10

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

theorem crstep_52_1 : addCountBin18.loopR c_51 52 (1 + cpref_52_0.length) cseg_52_1 cr_52_0 = c_52 := by decide +kernel
theorem cnonempty_52 : c_51.1.isEmpty = false := by decide
theorem crmax_52 : ((c_51.1.length - 1) / 52 == 0) = false := by decide
theorem ccoeffs_52 : binCountCoeffs18 (bins18For 2 52) ((c_51.1.length - 1) / 52) = cpref_52_1 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs
