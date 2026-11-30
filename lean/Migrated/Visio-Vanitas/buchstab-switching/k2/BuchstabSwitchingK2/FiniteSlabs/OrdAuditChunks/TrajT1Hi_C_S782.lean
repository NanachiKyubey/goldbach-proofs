import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D130

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_86_2 : addCountBin18.loopR c_85 86 (1 + cpref_86_1.length) cseg_86_2 cr_86_1 = c_86 := by decide +kernel
theorem cnonempty_86 : c_85.1.isEmpty = false := by decide
theorem crmax_86 : ((c_85.1.length - 1) / 86 == 0) = false := by decide
theorem ccoeffs_86 : binCountCoeffs18 (bins18For 1 86) ((c_85.1.length - 1) / 86) = cpref_86_2 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
