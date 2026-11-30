import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D91
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D92

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_39_6 : addCountBin18.loopR c_38 39 (1 + cpref_39_5.length) cseg_39_6 cr_39_5 = c_39 := by decide +kernel
theorem cnonempty_39 : c_38.1.isEmpty = false := by decide
theorem crmax_39 : ((c_38.1.length - 1) / 39 == 0) = false := by decide
theorem ccoeffs_39 : binCountCoeffs18 (bins18For 1 39) ((c_38.1.length - 1) / 39) = cpref_39_6 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
