import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_C_D8

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

theorem crstep_40_1 : addCountBin18.loopR c_39 40 (1 + cpref_40_0.length) cseg_40_1 cr_40_0 = c_40 := by decide +kernel
theorem cnonempty_40 : c_39.1.isEmpty = false := by decide
theorem crmax_40 : ((c_39.1.length - 1) / 40 == 0) = false := by decide
theorem ccoeffs_40 : binCountCoeffs18 (bins18For 2 40) ((c_39.1.length - 1) / 40) = cpref_40_1 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs
