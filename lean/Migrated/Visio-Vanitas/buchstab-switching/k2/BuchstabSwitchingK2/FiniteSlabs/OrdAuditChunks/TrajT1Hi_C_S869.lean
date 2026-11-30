import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D144
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D145

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_115_2 : addCountBin18.loopR c_114 115 (1 + cpref_115_1.length) cseg_115_2 cr_115_1 = c_115 := by decide +kernel
theorem cnonempty_115 : c_114.1.isEmpty = false := by decide
theorem crmax_115 : ((c_114.1.length - 1) / 115 == 0) = false := by decide
theorem ccoeffs_115 : binCountCoeffs18 (bins18For 1 115) ((c_114.1.length - 1) / 115) = cpref_115_2 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
