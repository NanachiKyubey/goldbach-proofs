import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D118

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_67_3 : addCountBin18.loopR c_66 67 (1 + cpref_67_2.length) cseg_67_3 cr_67_2 = c_67 := by decide +kernel
theorem cnonempty_67 : c_66.1.isEmpty = false := by decide
theorem crmax_67 : ((c_66.1.length - 1) / 67 == 0) = false := by decide
theorem ccoeffs_67 : binCountCoeffs18 (bins18For 1 67) ((c_66.1.length - 1) / 67) = cpref_67_3 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
