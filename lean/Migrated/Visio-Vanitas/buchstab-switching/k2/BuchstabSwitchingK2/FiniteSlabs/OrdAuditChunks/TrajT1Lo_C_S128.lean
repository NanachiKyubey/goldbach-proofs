import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_C_D10

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

theorem crstep_38_1 : addCountBin18.loopR c_37 38 (1 + cpref_38_0.length) cseg_38_1 cr_38_0 = c_38 := by decide +kernel
theorem cnonempty_38 : c_37.1.isEmpty = false := by decide
theorem crmax_38 : ((c_37.1.length - 1) / 38 == 0) = false := by decide
theorem ccoeffs_38 : binCountCoeffs18 (bins18For 1 38) ((c_37.1.length - 1) / 38) = cpref_38_1 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs
