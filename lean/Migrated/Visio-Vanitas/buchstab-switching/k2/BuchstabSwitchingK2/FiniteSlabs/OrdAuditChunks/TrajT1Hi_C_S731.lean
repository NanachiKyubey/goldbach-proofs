import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D121
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D122

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_72_3 : addCountBin18.loopR c_71 72 (1 + cpref_72_2.length) cseg_72_3 cr_72_2 = c_72 := by decide +kernel
theorem cnonempty_72 : c_71.1.isEmpty = false := by decide
theorem crmax_72 : ((c_71.1.length - 1) / 72 == 0) = false := by decide
theorem ccoeffs_72 : binCountCoeffs18 (bins18For 1 72) ((c_71.1.length - 1) / 72) = cpref_72_3 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
