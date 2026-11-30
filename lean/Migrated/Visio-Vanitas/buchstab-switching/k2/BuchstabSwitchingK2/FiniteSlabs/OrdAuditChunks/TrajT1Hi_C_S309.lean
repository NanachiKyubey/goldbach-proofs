import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D48
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D51

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_17_17 : addCountBin18.loopR c_16 17 (1 + cpref_17_16.length) cseg_17_17 cr_17_16 = c_17 := by decide +kernel
theorem cnonempty_17 : c_16.1.isEmpty = false := by decide
theorem crmax_17 : ((c_16.1.length - 1) / 17 == 0) = false := by decide
theorem ccoeffs_17 : binCountCoeffs18 (bins18For 1 17) ((c_16.1.length - 1) / 17) = cpref_17_17 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
