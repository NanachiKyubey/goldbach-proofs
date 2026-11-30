import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_C_D5

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

theorem crstep_27_2 : addCountBin18.loopR c_26 27 (1 + cpref_27_1.length) cseg_27_2 cr_27_1 = c_27 := by decide +kernel
theorem cnonempty_27 : c_26.1.isEmpty = false := by decide
theorem crmax_27 : ((c_26.1.length - 1) / 27 == 0) = false := by decide
theorem ccoeffs_27 : binCountCoeffs18 (bins18For 2 27) ((c_26.1.length - 1) / 27) = cpref_27_2 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs
