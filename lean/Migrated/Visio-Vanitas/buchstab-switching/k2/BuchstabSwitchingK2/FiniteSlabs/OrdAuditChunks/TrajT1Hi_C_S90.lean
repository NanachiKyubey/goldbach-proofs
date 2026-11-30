import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D8
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D15

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_8_37 : addCountBin18.loopR c_7 8 (1 + cpref_8_36.length) cseg_8_37 cr_8_36 = c_8 := by decide +kernel
theorem cnonempty_8 : c_7.1.isEmpty = false := by decide
theorem crmax_8 : ((c_7.1.length - 1) / 8 == 0) = false := by decide
theorem ccoeffs_8 : binCountCoeffs18 (bins18For 1 8) ((c_7.1.length - 1) / 8) = cpref_8_37 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
