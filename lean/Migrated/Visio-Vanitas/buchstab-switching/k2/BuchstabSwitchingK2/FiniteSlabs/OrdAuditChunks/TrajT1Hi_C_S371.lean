import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D59
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D62
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D61

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_21_13 : addCountBin18.loopR c_20 21 (1 + cpref_21_12.length) cseg_21_13 cr_21_12 = c_21 := by decide +kernel
theorem cnonempty_21 : c_20.1.isEmpty = false := by decide
theorem crmax_21 : ((c_20.1.length - 1) / 21 == 0) = false := by decide
theorem ccoeffs_21 : binCountCoeffs18 (bins18For 1 21) ((c_20.1.length - 1) / 21) = cpref_21_13 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
