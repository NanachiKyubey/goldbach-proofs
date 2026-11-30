import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D134

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_94_2 : addCountBin18.loopR c_93 94 (1 + cpref_94_1.length) cseg_94_2 cr_94_1 = c_94 := by decide +kernel
theorem cnonempty_94 : c_93.1.isEmpty = false := by decide
theorem crmax_94 : ((c_93.1.length - 1) / 94 == 0) = false := by decide
theorem ccoeffs_94 : binCountCoeffs18 (bins18For 1 94) ((c_93.1.length - 1) / 94) = cpref_94_2 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
