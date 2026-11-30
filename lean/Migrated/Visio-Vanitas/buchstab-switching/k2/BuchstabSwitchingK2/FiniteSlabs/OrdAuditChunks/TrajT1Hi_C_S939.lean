import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D156

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_150_1 : addCountBin18.loopR c_149 150 (1 + cpref_150_0.length) cseg_150_1 cr_150_0 = c_150 := by decide +kernel
theorem cnonempty_150 : c_149.1.isEmpty = false := by decide
theorem crmax_150 : ((c_149.1.length - 1) / 150 == 0) = false := by decide
theorem ccoeffs_150 : binCountCoeffs18 (bins18For 1 150) ((c_149.1.length - 1) / 150) = cpref_150_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
