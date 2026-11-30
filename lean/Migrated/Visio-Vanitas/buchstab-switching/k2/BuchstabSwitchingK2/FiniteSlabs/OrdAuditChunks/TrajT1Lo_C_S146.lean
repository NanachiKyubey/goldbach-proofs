import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_C_D12

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

theorem crstep_47_1 : addCountBin18.loopR c_46 47 (1 + cpref_47_0.length) cseg_47_1 cr_47_0 = c_47 := by decide +kernel
theorem cnonempty_47 : c_46.1.isEmpty = false := by decide
theorem crmax_47 : ((c_46.1.length - 1) / 47 == 0) = false := by decide
theorem ccoeffs_47 : binCountCoeffs18 (bins18For 1 47) ((c_46.1.length - 1) / 47) = cpref_47_1 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs
