import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D152

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_137_1 : addCountBin18.loopR c_136 137 (1 + cpref_137_0.length) cseg_137_1 cr_137_0 = c_137 := by decide +kernel
theorem cnonempty_137 : c_136.1.isEmpty = false := by decide
theorem crmax_137 : ((c_136.1.length - 1) / 137 == 0) = false := by decide
theorem ccoeffs_137 : binCountCoeffs18 (bins18For 1 137) ((c_136.1.length - 1) / 137) = cpref_137_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
