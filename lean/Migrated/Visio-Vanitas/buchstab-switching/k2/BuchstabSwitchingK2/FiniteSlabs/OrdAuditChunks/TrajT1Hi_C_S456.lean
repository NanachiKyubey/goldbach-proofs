import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D74
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D76

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_28_10 : addCountBin18.loopR c_27 28 (1 + cpref_28_9.length) cseg_28_10 cr_28_9 = c_28 := by decide +kernel
theorem cnonempty_28 : c_27.1.isEmpty = false := by decide
theorem crmax_28 : ((c_27.1.length - 1) / 28 == 0) = false := by decide
theorem ccoeffs_28 : binCountCoeffs18 (bins18For 1 28) ((c_27.1.length - 1) / 28) = cpref_28_10 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
