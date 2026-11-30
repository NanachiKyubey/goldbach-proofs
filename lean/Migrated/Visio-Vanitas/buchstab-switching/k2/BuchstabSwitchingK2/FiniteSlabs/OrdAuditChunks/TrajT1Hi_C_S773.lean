import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D128
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D129

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_83_2 : addCountBin18.loopR c_82 83 (1 + cpref_83_1.length) cseg_83_2 cr_83_1 = c_83 := by decide +kernel
theorem cnonempty_83 : c_82.1.isEmpty = false := by decide
theorem crmax_83 : ((c_82.1.length - 1) / 83 == 0) = false := by decide
theorem ccoeffs_83 : binCountCoeffs18 (bins18For 1 83) ((c_82.1.length - 1) / 83) = cpref_83_2 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
