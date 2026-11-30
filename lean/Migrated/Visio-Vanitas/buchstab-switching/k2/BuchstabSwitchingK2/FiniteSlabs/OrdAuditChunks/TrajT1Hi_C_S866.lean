import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D144

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_114_2 : addCountBin18.loopR c_113 114 (1 + cpref_114_1.length) cseg_114_2 cr_114_1 = c_114 := by decide +kernel
theorem cnonempty_114 : c_113.1.isEmpty = false := by decide
theorem crmax_114 : ((c_113.1.length - 1) / 114 == 0) = false := by decide
theorem ccoeffs_114 : binCountCoeffs18 (bins18For 1 114) ((c_113.1.length - 1) / 114) = cpref_114_2 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
