import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D113
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D114

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_61_4 : addCountBin18.loopR c_60 61 (1 + cpref_61_3.length) cseg_61_4 cr_61_3 = c_61 := by decide +kernel
theorem cnonempty_61 : c_60.1.isEmpty = false := by decide
theorem crmax_61 : ((c_60.1.length - 1) / 61 == 0) = false := by decide
theorem ccoeffs_61 : binCountCoeffs18 (bins18For 1 61) ((c_60.1.length - 1) / 61) = cpref_61_4 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
