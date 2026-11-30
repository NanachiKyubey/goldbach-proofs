import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D145

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_117_1 : addCountBin18.loopR c_116 117 (1 + cpref_117_0.length) cseg_117_1 cr_117_0 = c_117 := by decide +kernel
theorem cnonempty_117 : c_116.1.isEmpty = false := by decide
theorem crmax_117 : ((c_116.1.length - 1) / 117 == 0) = false := by decide
theorem ccoeffs_117 : binCountCoeffs18 (bins18For 1 117) ((c_116.1.length - 1) / 117) = cpref_117_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
