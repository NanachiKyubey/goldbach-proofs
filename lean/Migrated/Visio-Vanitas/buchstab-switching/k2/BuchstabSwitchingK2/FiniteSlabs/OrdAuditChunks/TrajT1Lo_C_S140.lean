import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_C_D11

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

theorem crstep_44_1 : addCountBin18.loopR c_43 44 (1 + cpref_44_0.length) cseg_44_1 cr_44_0 = c_44 := by decide +kernel
theorem cnonempty_44 : c_43.1.isEmpty = false := by decide
theorem crmax_44 : ((c_43.1.length - 1) / 44 == 0) = false := by decide
theorem ccoeffs_44 : binCountCoeffs18 (bins18For 1 44) ((c_43.1.length - 1) / 44) = cpref_44_1 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs
