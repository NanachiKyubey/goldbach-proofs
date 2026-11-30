import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D25
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D30

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_11_27 : addCountBin18.loopR c_10 11 (1 + cpref_11_26.length) cseg_11_27 cr_11_26 = c_11 := by decide +kernel
theorem cnonempty_11 : c_10.1.isEmpty = false := by decide
theorem crmax_11 : ((c_10.1.length - 1) / 11 == 0) = false := by decide
theorem ccoeffs_11 : binCountCoeffs18 (bins18For 1 11) ((c_10.1.length - 1) / 11) = cpref_11_27 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
