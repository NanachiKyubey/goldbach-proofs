import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D146

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_120_1 : addCountBin18.loopR c_119 120 (1 + cpref_120_0.length) cseg_120_1 cr_120_0 = c_120 := by decide +kernel
theorem cnonempty_120 : c_119.1.isEmpty = false := by decide
theorem crmax_120 : ((c_119.1.length - 1) / 120 == 0) = false := by decide
theorem ccoeffs_120 : binCountCoeffs18 (bins18For 1 120) ((c_119.1.length - 1) / 120) = cpref_120_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
